import Polylog.BitWeak

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Modules regrouped and
imports narrowed for Lean 4.37. Selection based on the previous
Astra upper bound with the local arithmetic and matrix encodings. -/

-- Source Encoding/Encode3.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace NaturalArray
open WordList
def encode (xs : List ℕ) : List Bool := WordList.encode (xs.map Nat.bits)
lemma product_le (xs : List ℕ) : xs.prod≤2^(xs.map (fun n=>n.bits.length)).sum := by
  induction xs with
  | nil => simp only [List.prod_nil,List.map_nil,List.sum_nil,pow_zero,Nat.le_refl]
  | cons x xs ih =>
    simp only [List.prod_cons,List.map_cons,List.sum_cons,pow_add]
    apply Nat.mul_le_mul _ ih
    have hh := BinarySubtraction.value_lt x.bits
    rw [value_bits] at hh
    exact hh.le
lemma product_length (xs : List ℕ) : xs.prod.bits.length≤(xs.map (fun n=>n.bits.length)).sum+1 := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  apply (product_le xs).trans_lt
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)
def mulOp (x : List Bool) : List Bool :=
  (value (extractPrefix (discardPrefix x))*value (discardPrefix (discardPrefix x))).bits
noncomputable def mulOp_computes : PolyComputes mulOp :=
  NatOps.mul (discardPrefix_computes.comp extractPrefix_computes) (discardPrefix_computes.comp discardPrefix_computes)
lemma fold_mul (xs : List ℕ) (a : ℕ) (ctx : List Bool) :
    (xs.map Nat.bits).foldl (Fold.operation mulOp ctx) a.bits=(a*xs.prod).bits := by
  induction xs generalizing a with
  | nil => simp only [List.map_nil,List.foldl_nil,List.prod_nil,mul_one]
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons,Fold.operation,mulOp,
      extractPrefix_pairBits,discardPrefix_pairBits,value_bits,ih,List.prod_cons]
    congr 1
    ring
noncomputable def productWords (x : List Bool) : List Bool :=
  Fold.run mulOp (4*Polynomial.X+4) (Fold.pack x [] (1:ℕ).bits)
noncomputable def productWords_computes : PolyComputes productWords :=
  (Fold.pack_computes id_computes (const_computes []) (const_computes (1:ℕ).bits)).comp
    (Fold.run_computes mulOp_computes (4*Polynomial.X+4))
lemma productWords_encode (xs : List ℕ) : productWords (encode xs)=xs.prod.bits := by
  unfold productWords encode
  rw [Fold.run_encode mulOp (4*Polynomial.X+4) [] (1:ℕ).bits (xs.map Nat.bits)
    (1+(WordList.encode (xs.map Nat.bits)).length)]
  · simp only [fold_mul,one_mul]
  · intro n
    rw [←List.map_take,fold_mul,one_mul]
    have hp := product_length (xs.take n)
    have hl := WordList.length_encode (xs.take n |>.map Nat.bits)
    have ht := WordList.length_encode_take (xs.map Nat.bits) n
    rw [←List.map_take] at ht
    simp only [List.map_map,Function.comp_def] at hl
    omega
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      Fold.length_pack,List.length_nil,Nat.mul_zero,Nat.add_zero]
    omega

noncomputable def exponentiate (x : List Bool) : List Bool := productWords (repeatWords x)
noncomputable def exponentiate_computes : PolyComputes exponentiate := repeatWords_computes.comp productWords_computes
lemma exponentiate_pair (u : List Bool) (a : ℕ) : exponentiate (pairBits (u,a.bits))=(a^u.length).bits := by
  rw [exponentiate,repeatWords_pair]
  have he : WordList.encode (List.replicate u.length a.bits)=encode (List.replicate u.length a) := by
    simp only [encode,List.map_replicate]
  rw [he,productWords_encode,List.prod_replicate]

def nextOp : List Bool → List Bool := UnaryResources.inc ∘ discardPrefix
noncomputable def nextOp_computes : PolyComputes nextOp := discardPrefix_computes.comp UnaryResources.inc_computes
noncomputable def factorialWords (u : List Bool) : List Bool :=
  productWords (mapWith nextOp (pairBits ([],BinaryEllipsoidInitial.indices u)))
noncomputable def factorialWords_computes : PolyComputes factorialWords := by
  unfold factorialWords
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],BinaryEllipsoidInitial.indices input))
      (g:=productWords ∘ mapWith nextOp)
      ((const_computes []).pair BinaryEllipsoidInitial.indices_computes)
      (PolyComputes.comp (f:=mapWith nextOp) (g:=productWords)
        (mapWith_computes nextOp_computes) productWords_computes))
lemma factorial_list (n : ℕ) : ((List.range n).map (fun i=>i+1)).prod=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,List.prod_append,ih]; simp [Nat.factorial_succ,mul_comm]
lemma factorialWords_replicate (n : ℕ) : factorialWords (List.replicate n true)=n.factorial.bits := by
  simp only [factorialWords,BinaryEllipsoidInitial.indices,BinaryEllipsoidInitial.dummy,
    Function.comp_apply,repeatWords_pair,List.length_replicate,Indices.run_encode,List.length_replicate]
  rw [mapWith_encode]
  simp only [List.map_map,Function.comp_def,nextOp,discardPrefix_pairBits,UnaryResources.inc,value_bits]
  simpa only [encode,List.map_map,Function.comp_def,factorial_list] using
    productWords_encode ((List.range n).map (fun i=>i+1))

lemma bits_length_log (n : ℕ) (hn : n≠0) : n.bits.length=n.log2+1 := by
  rw [Nat.size_eq_bits_len]
  have hl := Nat.size_le.mpr (Nat.lt_log2_self (n:=n))
  have hh := (Nat.log2_lt hn).mpr (Nat.lt_size_self n)
  omega
noncomputable def unaryLog (x : List Bool) : List Bool :=
  if value x=0 then [true] else RepeatedAppend.copies (BinaryArithmetic.normalize x).length [true]
noncomputable def unaryLog_computes : PolyComputes unaryLog := by
  unfold unaryLog
  have hh := (NatOps.zero id_computes).cond (const_computes [true])
    (UnaryResources.copy_computes BinaryArithmetic.normalize_computes (const_computes [true]))
  simpa only [id_eq,decide_eq_true_eq] using hh
lemma unaryLog_bits (n : ℕ) : unaryLog n.bits=List.replicate (n.log2+1) true := by
  simp only [unaryLog,value_bits,BinaryArithmetic.normalize_eq_bits]
  by_cases hn : n=0
  · subst n; rfl
  · rw [ite_eq_right hn]
    change RepeatedAppend.copies n.bits.length (List.replicate 1 true)=_
    rw [UnaryResources.copies_replicate,Nat.mul_one,bits_length_log n hn]
end NaturalArray
end MetricKMedianRecovery.BitMachine

end OAI

-- Source Recovery/Pack9.lean
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid
namespace BinaryDecision
open UnaryResources NaturalArray

def pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) : List Bool :=
  pairBits (List.replicate n true,pairBits (List.replicate m true,
    pairBits (B.bits,pairBits (H.bits,BinaryRow.rowsEncode (List.ofFn (fun r=>integerRow (A r) (b r)))))))
def nword : List Bool → List Bool := extractPrefix
def rest₁ : List Bool → List Bool := discardPrefix
def mword : List Bool → List Bool := extractPrefix ∘ rest₁
def rest₂ : List Bool → List Bool := discardPrefix ∘ rest₁
def bound : List Bool → List Bool := extractPrefix ∘ rest₂
def rest₃ : List Bool → List Bool := discardPrefix ∘ rest₂
def height : List Bool → List Bool := extractPrefix ∘ rest₃
def rows : List Bool → List Bool := discardPrefix ∘ rest₃
noncomputable def nword_computes : PolyComputes nword := extractPrefix_computes
noncomputable def rest₁_computes : PolyComputes rest₁ := discardPrefix_computes
noncomputable def mword_computes : PolyComputes mword := rest₁_computes.comp extractPrefix_computes
noncomputable def rest₂_computes : PolyComputes rest₂ := rest₁_computes.comp discardPrefix_computes
noncomputable def bound_computes : PolyComputes bound := rest₂_computes.comp extractPrefix_computes
noncomputable def rest₃_computes : PolyComputes rest₃ := rest₂_computes.comp discardPrefix_computes
noncomputable def height_computes : PolyComputes height := rest₃_computes.comp extractPrefix_computes
noncomputable def rows_computes : PolyComputes rows := rest₃_computes.comp discardPrefix_computes
lemma projections_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    nword (pack A b B H)=List.replicate n true ∧ mword (pack A b B H)=List.replicate m true ∧
    bound (pack A b B H)=B.bits ∧ height (pack A b B H)=H.bits ∧
    rows (pack A b B H)=BinaryRow.rowsEncode (List.ofFn (fun r=>integerRow (A r) (b r))) := by
  simp only [pack,nword,mword,rest₁,rest₂,rest₃,bound,height,rows,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,and_self]
noncomputable def dim : List Bool → List Bool := lengthBits ∘ nword
noncomputable def count : List Bool → List Bool := lengthBits ∘ mword
noncomputable def dim_computes : PolyComputes dim := nword_computes.comp lengthBits_computes
noncomputable def count_computes : PolyComputes count := mword_computes.comp lengthBits_computes
lemma dim_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) : dim (pack A b B H)=n.bits := by
  rw [dim,Function.comp_apply,lengthBits_eq,(projections_pack A b B H).1,List.length_replicate]
lemma count_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) : count (pack A b B H)=m.bits := by
  rw [count,Function.comp_apply,lengthBits_eq,(projections_pack A b B H).2.1,List.length_replicate]

def nextDim (x : List Bool) : List Bool := nword x++[true]
noncomputable def nextDim_computes : PolyComputes nextDim := nword_computes.append (const_computes [true])
lemma nextDim_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    nextDim (pack A b B H)=List.replicate (n+1) true := by
  rw [nextDim,(projections_pack A b B H).1,List.replicate_succ']
noncomputable def rowFactor (x : List Bool) : List Bool :=
  (value (count x)+2*value (dim x)+2*(value (dim x)+1)).bits
noncomputable def rowFactor_computes : PolyComputes rowFactor := by
  unfold rowFactor
  have hh := NatOps.add (NatOps.add count_computes (NatOps.mul (const_computes (2:ℕ).bits) dim_computes))
    (NatOps.mul (const_computes (2:ℕ).bits) (NatOps.add dim_computes (const_computes (1:ℕ).bits)))
  simpa only [value_bits] using hh
noncomputable def base (x : List Bool) : List Bool := (value (rowFactor x)*(value (height x)*value (height x))).bits
noncomputable def base_computes : PolyComputes base := by
  unfold base
  have hh := NatOps.mul rowFactor_computes (NatOps.mul height_computes height_computes)
  simpa only [value_bits] using hh
noncomputable def power (x : List Bool) : List Bool := exponentiate (pairBits (nextDim x,base x))
noncomputable def power_computes : PolyComputes power := (nextDim_computes.pair base_computes).comp exponentiate_computes
noncomputable def factorial : List Bool → List Bool := factorialWords ∘ nextDim
noncomputable def factorial_computes : PolyComputes factorial := nextDim_computes.comp factorialWords_computes
noncomputable def gap (x : List Bool) : List Bool := (value (factorial x)*value (power x)).bits
noncomputable def gap_computes : PolyComputes gap := NatOps.mul factorial_computes power_computes
lemma gap_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    gap (pack A b B H)=(gapDenominator m n H).bits := by
  simp only [gap,factorial,Function.comp_apply,nextDim_pack,factorialWords_replicate,power,base,
    rowFactor,count_pack,dim_pack,(projections_pack A b B H).2.2.2.1,value_bits]
  rw [exponentiate_pair,List.length_replicate,value_bits]
  simp only [gapDenominator,pow_two]
noncomputable def doubledGap (x : List Bool) : List Bool := (2*value (gap x)).bits
noncomputable def doubledGap_computes : PolyComputes doubledGap := by
  unfold doubledGap
  have hh := NatOps.mul (const_computes (2:ℕ).bits) gap_computes
  simpa only [value_bits] using hh
noncomputable def epsilon (x : List Bool) : List Bool := BinaryRational.encode (1/(value (doubledGap x):ℚ))
noncomputable def epsilon_computes : PolyComputes epsilon := RatOps.div (RatOps.const 1) (RatOps.nat doubledGap_computes)
lemma epsilon_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    epsilon (pack A b B H)=BinaryRational.encode (gapEpsilon m n H) := by
  simp only [epsilon,doubledGap,gap_pack,value_bits,gapEpsilon,Nat.cast_mul,Nat.cast_ofNat]
noncomputable def precisionArg (x : List Bool) : List Bool := (value (doubledGap x)*value (height x)).bits
noncomputable def precisionArg_computes : PolyComputes precisionArg := NatOps.mul doubledGap_computes height_computes
noncomputable def precision : List Bool → List Bool := unaryLog ∘ precisionArg
noncomputable def precision_computes : PolyComputes precision := precisionArg_computes.comp unaryLog_computes
lemma precision_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    precision (pack A b B H)=List.replicate (precisionLog m n H) true := by
  simp only [precision,Function.comp_apply,precisionArg,doubledGap,gap_pack,
    (projections_pack A b B H).2.2.2.1,value_bits,unaryLog_bits,precisionLog]
noncomputable def radius (x : List Bool) : List Bool := (value (dim x)*(value (bound x)+1)).bits
noncomputable def radius_computes : PolyComputes radius := by
  unfold radius
  have hh := NatOps.mul dim_computes (NatOps.add bound_computes (const_computes (1:ℕ).bits))
  simpa only [value_bits] using hh
lemma radius_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    radius (pack A b B H)=(n*(B+1)).bits := by
  simp only [radius,dim_pack,(projections_pack A b B H).2.2.1,value_bits]
noncomputable def radiusPrecision : List Bool → List Bool := unaryLog ∘ radius
noncomputable def radiusPrecision_computes : PolyComputes radiusPrecision := radius_computes.comp unaryLog_computes
lemma radiusPrecision_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    radiusPrecision (pack A b B H)=List.replicate (radiusLog n B) true := by
  simp only [radiusPrecision,Function.comp_apply,radius_pack,unaryLog_bits,radiusLog]
end BinaryDecision
end MetricKMedianRecovery.BitMachine

end OAI
