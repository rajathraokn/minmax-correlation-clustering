/-
Modified file. This module contains code from OpenAI's Lean library
https://github.com/openai/math (commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
directory lean/OAI/Combinatorics/KMedianRecovery/), licensed under the Apache
License 2.0; see machine/LICENSE-OpenAI-Math. The upstream code was changed for
this release: whole files or excerpts were concatenated into this module, in some
modules together with project code, and ported from Lean 4.34.1 / Mathlib d13f23b
to Lean 4.20.1 / Mathlib 5c0c94b by mechanical rewriting. machine/README.md
describes the changes, and machine/PROVENANCE.json lists the upstream files.
-/
import PLumen
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace RationalMatrix
open WordList

def getRow : List Bool → List Bool := Lookup.run ∘ swapWords
noncomputable def getRow_computes : PolyComputes getRow := swapWords_computes.comp Lookup.run_computes
lemma getRow_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    getRow (pairBits (encode A,i.val.bits))=rowEncode (A i) := by
  simp only [getRow,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits,
    encode,lookup_ofFn]

def entryInput (x : List Bool) : List Bool := pairBits (discardPrefix x,getRow (extractPrefix x))
noncomputable def entryInput_computes : PolyComputes entryInput :=
  discardPrefix_computes.pair (extractPrefix_computes.comp getRow_computes)
def getEntry : List Bool → List Bool := Lookup.run ∘ entryInput
noncomputable def getEntry_computes : PolyComputes getEntry := entryInput_computes.comp Lookup.run_computes
lemma getEntry_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    getEntry (pairBits (pairBits (encode A,i.val.bits),j.val.bits))=BinaryRational.encode (A i j) := by
  simp only [getEntry,Function.comp_apply,entryInput,extractPrefix_pairBits,discardPrefix_pairBits,
    getRow_encode,rowEncode_eq,lookup_ofFn]

end RationalMatrix
end MetricKMedianRecovery.BitMachine

end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace Signed

lemma signed_ediv_nat (s : Bool) (n d : ℕ) : signed s n/(d:ℤ)=
    if d=0 then 0 else if s then
      if n%d=0 then signed true (n/d) else signed true (n/d+1)
    else signed false (n/d) := by
  by_cases hd : d=0
  · simp only [hd,Int.natCast_zero,Int.ediv_zero,ite_true]
  · have hp : (0:ℤ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd
    cases s with
    | false => simp only [if_neg hd,Bool.false_eq_true,ite_false,signed,Int.natCast_ediv]
    | true =>
      simp only [if_neg hd,ite_true,signed,Int.neg_ediv,Int.natCast_ediv,
        Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero,Int.sign_eq_one_of_pos hp]
      split_ifs <;> omega

def divNatWords (x : List Bool) : List Bool :=
  if value (discardPrefix x)=0 then encode 0
  else if sign (extractPrefix x) then
    if mag (extractPrefix x)%value (discardPrefix x)=0 then
      pack true (mag (extractPrefix x)/value (discardPrefix x)).bits
    else pack true (mag (extractPrefix x)/value (discardPrefix x)+1).bits
  else pack false (mag (extractPrefix x)/value (discardPrefix x)).bits

noncomputable def divNatWords_computes : PolyComputes divNatWords := by
  have hm := extractPrefix_computes.comp tail_computes
  have hq := NatOps.div hm discardPrefix_computes
  have hq1 := NatOps.add hq (const_computes (Nat.bits 1))
  have hz := NatOps.zero (NatOps.mod hm discardPrefix_computes)
  have hneg := hz.cond (pack_computes (const_computes [true]) hq)
    (pack_computes (const_computes [true]) hq1)
  have hs := extractPrefix_computes.comp sign_computes
  have hsign := hs.cond hneg (pack_computes (const_computes [false]) hq)
  have hd := NatOps.zero discardPrefix_computes
  have hh := hd.cond (const_computes (encode 0)) hsign
  unfold divNatWords mag
  convert hh using 1
  funext x
  simp only [Function.comp_def,value_bits,decide_eq_true_eq]

lemma divNatWords_spec (x : List Bool) : divNatWords x=
    encode (decode (extractPrefix x)/(value (discardPrefix x):ℤ)) := by
  change _=encode (signed (sign (extractPrefix x)) (mag (extractPrefix x))/_)
  rw [signed_ediv_nat]
  unfold divNatWords
  split_ifs <;> simp only [pack_bits]

noncomputable def divisionNat : Turing.TapePoly
    (fun p : ℤ×ℕ=>pairBits (encode p.1,p.2.bits)) encode (fun p=>p.1/(p.2:ℤ)) :=
  divNatWords_computes.reencode _ _ (fun p=>by
    simp only [divNatWords_spec,extractPrefix_pairBits,discardPrefix_pairBits,encode_decode,value_bits])

end Signed
namespace BinaryRational

def floorWords : List Bool → List Bool := Signed.divNatWords
noncomputable def floorWords_computes : PolyComputes floorWords := Signed.divNatWords_computes
lemma floorWords_encode (x : ℚ) : floorWords (encode x)=Signed.encode (⌊x⌋:ℤ) := by
  simp only [floorWords,Signed.divNatWords_spec,encode,extractPrefix_pairBits,discardPrefix_pairBits,
    Signed.encode_decode,value_bits,Rat.floor_def]
noncomputable def floor : Turing.TapePoly encode Signed.encode (fun x:ℚ=>(⌊x⌋:ℤ)) :=
  floorWords_computes.reencode _ _ floorWords_encode

def ceilWords : List Bool → List Bool := (fun x=>Signed.encode (-Signed.decode x)) ∘ floorWords ∘ negWords
noncomputable def ceilWords_computes : PolyComputes ceilWords :=
  (negWords_computes.comp floorWords_computes).comp Signed.neg_computes
lemma ceilWords_encode (x : ℚ) : ceilWords (encode x)=Signed.encode (⌈x⌉:ℤ) := by
  simp only [ceilWords,Function.comp_apply,negWords_encode,floorWords_encode,Signed.encode_decode,
    Int.floor_neg,neg_neg]
noncomputable def ceil : Turing.TapePoly encode Signed.encode (fun x:ℚ=>(⌈x⌉:ℤ)) :=
  ceilWords_computes.reencode _ _ ceilWords_encode

end BinaryRational
end MetricKMedianRecovery.BitMachine

end OAI

namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace BinarySqrt

def next (n : ℕ) (s : ℕ×ℕ) : ℕ×ℕ :=
  let m := (s.1+s.2)/2
  if m*m≤n then (m,s.2) else (s.1,m)
def interval (n : ℕ) : ℕ → ℕ×ℕ
  | 0 => (0,n+1)
  | t+1 => next n (interval n t)
def Bracket (n : ℕ) (s : ℕ×ℕ) : Prop :=
  s.1<s.2 ∧ s.1*s.1≤n ∧ n<s.2*s.2 ∧ s.2≤n+1
lemma initial_bracket (n : ℕ) : Bracket n (0,n+1) := by
  simp only [Bracket]
  constructor
  · omega
  constructor
  · omega
  constructor
  · nlinarith
  · exact le_rfl
lemma next_bracket {n : ℕ} {s : ℕ×ℕ} (h : Bracket n s) : Bracket n (next n s) := by
  obtain ⟨l,u⟩ := s
  let m := (l+u)/2
  have hl : l ≤ m := by dsimp [m]; dsimp [Bracket] at h; omega
  have hu : m<u := by dsimp [m]; dsimp [Bracket] at h; omega
  change Bracket n (if m*m≤n then (m,u) else (l,m))
  split_ifs with hm
  · exact ⟨hu,hm,h.2.2.1,h.2.2.2⟩
  · have hlm : l < m := by nlinarith [h.2.1]
    exact ⟨hlm,h.2.1,Nat.lt_of_not_ge hm,hu.le.trans h.2.2.2⟩
lemma interval_bracket (n t : ℕ) : Bracket n (interval n t) := by
  induction t with
  | zero => exact initial_bracket n
  | succ t ih => exact next_bracket ih
lemma next_width {n : ℕ} {s : ℕ×ℕ} (h : s.1<s.2) :
    (next n s).2-(next n s).1-1≤(s.2-s.1-1)/2 := by
  obtain ⟨l,u⟩ := s
  dsimp only at h
  dsimp only [next]
  split_ifs <;> dsimp only <;> omega
lemma interval_width (n t : ℕ) : (interval n t).2-(interval n t).1-1≤n/2^t := by
  induction t with
  | zero => simp [interval]
  | succ t ih =>
    have hh := next_width (n:=n) (interval_bracket n t).1
    calc
      _ ≤ ((interval n t).2-(interval n t).1-1)/2 := hh
      _ ≤ (n/2^t)/2 := Nat.div_le_div_right ih
      _ = n/2^(t+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]
lemma interval_correct (n t : ℕ) (ht : n.size≤t) : (interval n t).1=Nat.sqrt n := by
  have hb := interval_bracket n t
  have hw := interval_width n t
  have hn : n<2^t := Nat.size_le.mp ht
  rw [Nat.div_eq_of_lt hn] at hw
  have hl := Nat.le_sqrt.mpr hb.2.1
  have hu := Nat.sqrt_lt.mpr hb.2.2.1
  omega

def pack (n l u : ℕ) : List Bool := pairBits (n.bits,pairBits (l.bits,u.bits))
def low (x : List Bool) : List Bool := extractPrefix (discardPrefix x)
def high (x : List Bool) : List Bool := discardPrefix (discardPrefix x)
noncomputable def low_computes : PolyComputes low := discardPrefix_computes.comp extractPrefix_computes
noncomputable def high_computes : PolyComputes high := discardPrefix_computes.comp discardPrefix_computes

def middle (x : List Bool) : List Bool := ((value (low x)+value (high x))/2).bits
noncomputable def middle_computes : PolyComputes middle := by
  have hh := NatOps.div (NatOps.add low_computes high_computes) (const_computes (Nat.bits 2))
  change PolyComputes (fun x => ((value (low x)+value (high x))/2).bits)
  simpa only [value_bits] using hh

def leftCase (x : List Bool) : List Bool := pairBits (extractPrefix x,pairBits (middle x,high x))
def rightCase (x : List Bool) : List Bool := pairBits (extractPrefix x,pairBits (low x,middle x))
noncomputable def leftCase_computes : PolyComputes leftCase := extractPrefix_computes.pair
  (middle_computes.pair high_computes)
noncomputable def rightCase_computes : PolyComputes rightCase := extractPrefix_computes.pair
  (low_computes.pair middle_computes)
def step (x : List Bool) : List Bool :=
  if value (middle x)*value (middle x)≤value (extractPrefix x) then leftCase x else rightCase x
noncomputable def step_computes : PolyComputes step := by
  have hh := (NatOps.le (NatOps.mul middle_computes middle_computes) extractPrefix_computes).cond
    leftCase_computes rightCase_computes
  unfold step
  simpa only [value_bits,decide_eq_true_eq] using hh
lemma step_pack (n l u : ℕ) : step (pack n l u)=pack n (next n (l,u)).1 (next n (l,u)).2 := by
  simp only [step,middle,low,high,pack,extractPrefix_pairBits,discardPrefix_pairBits,value_bits,
    leftCase,rightCase,next]
  split_ifs <;> rfl
lemma iterate_pack (n t : ℕ) : step^[t] (pack n 0 (n+1))=
    pack n (interval n t).1 (interval n t).2 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,step_pack]; rfl
lemma length_pack (n l u : ℕ) : (pack n l u).length=2*n.size+2*l.size+u.size+2 := by
  simp only [pack,pairBits_length,Nat.size_eq_bits_len]
  omega
lemma iterate_length (n t : ℕ) : (step^[t] (pack n 0 (n+1))).length≤5*n.size+5 := by
  rw [iterate_pack,length_pack]
  have hh := interval_bracket n t
  have hu : (interval n t).2.size≤n.size+1 := by
    have h := Nat.size_le_size (hh.2.2.2.trans (Nat.lt_size_self n))
    simpa only [Nat.size_pow] using h
  have hl := Nat.size_le_size hh.1.le
  omega

def startWords (x : List Bool) : List Bool := pairBits (x,pairBits ([],(value x+1).bits))
noncomputable def startWords_computes : PolyComputes startWords := by
  have hs := NatOps.add id_computes (const_computes (Nat.bits 1))
  have hh := id_computes.pair ((const_computes []).pair hs)
  change PolyComputes (fun x => pairBits (x,pairBits ([],(value x+1).bits)))
  simpa only [value_bits,id_eq] using hh
lemma startWords_bits (n : ℕ) : startWords n.bits=pack n 0 (n+1) := by
  simp only [startWords,value_bits,pack,Nat.zero_bits]

noncomputable def run (x : List Bool) : List Bool :=
  low (BoundedIteration.polynomialRun step (Polynomial.X+1) (10*(Polynomial.X+1)) (startWords x))
noncomputable def run_computes : PolyComputes run :=
  (startWords_computes.comp (BoundedIteration.polynomialRun_computes step_computes
    (Polynomial.X+1) (10*(Polynomial.X+1)))).comp low_computes
lemma run_bits (n : ℕ) : run n.bits=(Nat.sqrt n).bits := by
  rw [run,startWords_bits,BoundedIteration.polynomialRun_eq]
  · rw [iterate_pack]
    simp only [low,pack,discardPrefix_pairBits,extractPrefix_pairBits]
    congr 1
    apply interval_correct
    have hp := length_pack n 0 (n+1)
    simp only [pack] at hp
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    omega
  · intro j _
    have hh := iterate_length n j
    simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,length_pack]
    omega
noncomputable def sqrt : Turing.TapePoly Nat.bits Nat.bits Nat.sqrt :=
  run_computes.reencode _ _ run_bits
end BinarySqrt
end MetricKMedianRecovery.BitMachine

end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace BinaryEllipsoidRoot

def numAbs (x : List Bool) : List Bool := (extractPrefix (extractPrefix x)).tail
def den (x : List Bool) : List Bool := discardPrefix (extractPrefix x)
def precision (x : List Bool) : List Bool := discardPrefix x
noncomputable def numAbs_computes : PolyComputes numAbs :=
  (extractPrefix_computes.comp extractPrefix_computes).comp tail_computes
noncomputable def den_computes : PolyComputes den := extractPrefix_computes.comp discardPrefix_computes
noncomputable def precision_computes : PolyComputes precision := discardPrefix_computes

def radicand (x : List Bool) : List Bool :=
  (value (numAbs x)*value (den x)*(value (precision x)*value (precision x))).bits
noncomputable def radicand_computes : PolyComputes radicand := by
  have hh := NatOps.mul (NatOps.mul numAbs_computes den_computes)
    (NatOps.mul precision_computes precision_computes)
  change PolyComputes (fun x => (value (numAbs x)*value (den x)*(value (precision x)*value (precision x))).bits)
  simpa only [value_bits] using hh
noncomputable def upper (x : List Bool) : List Bool := (value (BinarySqrt.run (radicand x))+1).bits
noncomputable def upper_computes : PolyComputes upper := by
  have hh := NatOps.add (radicand_computes.comp BinarySqrt.run_computes) (const_computes (Nat.bits 1))
  change PolyComputes (fun x => (value (BinarySqrt.run (radicand x))+1).bits)
  simpa only [value_bits,Function.comp_apply] using hh

def denom (x : List Bool) : List Bool := (value (den x)*value (precision x)).bits
noncomputable def denom_computes : PolyComputes denom := NatOps.mul den_computes precision_computes
noncomputable def rawWords (x : List Bool) : List Bool :=
  pairBits (Signed.encode (value (upper x):ℤ),denom x)
noncomputable def rawWords_computes : PolyComputes rawWords :=
  (Signed.cast_computes upper_computes).pair denom_computes
noncomputable def run : List Bool → List Bool := BinaryRational.reduce ∘ rawWords
noncomputable def run_computes : PolyComputes run := rawWords_computes.comp BinaryRational.reduce_computes
lemma run_encode (q : ℚ) (D : ℕ) : run (pairBits (BinaryRational.encode q,D.bits))=
    BinaryRational.encode (Ellipsoid.rationalRootUpper D q) := by
  simp only [run,Function.comp_apply,rawWords,upper,denom,radicand,numAbs,den,precision,
    BinaryRational.encode,extractPrefix_pairBits,discardPrefix_pairBits,Signed.encode,
    List.tail_cons,value_bits,BinarySqrt.run_bits]
  rw [BinaryRational.reduce_correct]
  change BinaryRational.encode (BinaryRational.decode (pairBits
    (Signed.encode (((Nat.sqrt (q.num.natAbs*q.den*(D*D))+1):ℕ):ℤ),
      (q.den*D).bits)))=BinaryRational.encode _
  rw [BinaryRational.decode_pair,Rat.mkRat_eq_div]
  congr 1
  simp only [Ellipsoid.rationalRootUpper,Ellipsoid.sqrtUpperFraction,pow_two,Int.cast_natCast]

noncomputable def rationalRootUpper : Turing.TapePoly
    (fun p : ℚ×ℕ => pairBits (BinaryRational.encode p.1,p.2.bits)) BinaryRational.encode
    (fun p => Ellipsoid.rationalRootUpper p.2 p.1) :=
  run_computes.reencode _ _ (fun p => run_encode p.1 p.2)
end BinaryEllipsoidRoot
open WordOperations BinaryArithmetic
open scoped Matrix
namespace WordList
noncomputable def pointwise (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  mapWith (f ∘ discardPrefix) (pairBits ([],Zip.run x))
noncomputable def pointwise_computes {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (pointwise f) := by
  unfold pointwise
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f := fun input => pairBits ([], Zip.run input))
      (g := mapWith (f ∘ discardPrefix))
      (PolyComputes.comp (f := Zip.run) (g := fun input => pairBits ([], input))
        Zip.run_computes IntegerArray.prefixEmpty_computes)
      (mapWith_computes (f := f ∘ discardPrefix)
        (PolyComputes.comp (f := discardPrefix) (g := f) discardPrefix_computes hf)))
lemma zip_ofFn {n : ℕ} {α β : Type*} (u : Fin n → α) (v : Fin n → β) :
    (List.ofFn u).zip (List.ofFn v)=List.ofFn (fun i=>(u i,v i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_zip,List.getElem_ofFn]
lemma pointwise_ofFn {n : ℕ} (f : List Bool → List Bool) (u v : Fin n → List Bool) :
    pointwise f (pairBits (encode (List.ofFn u),encode (List.ofFn v)))=
      encode (List.ofFn (fun i=>f (pairBits (u i,v i)))) := by
  simp only [pointwise,Zip.run_encode,zip_ofFn,List.map_ofFn,mapWith_ofFn,
    Function.comp_apply,discardPrefix_pairBits]
end WordList
namespace RationalMatrix
open WordList
noncomputable def vectorAdd : List Bool → List Bool := pointwise BinaryRational.addWords
noncomputable def vectorAdd_computes : PolyComputes vectorAdd := pointwise_computes BinaryRational.addWords_computes
lemma vectorAdd_encode {n : ℕ} (u v : Fin n → ℚ) :
    vectorAdd (pairBits (rowEncode u,rowEncode v))=rowEncode (u+v) := by
  simp only [vectorAdd,rowEncode_eq,pointwise_ofFn,BinaryRational.addWords_pair,Pi.add_apply]
noncomputable def vectorSub : List Bool → List Bool := pointwise BinaryRational.subWords
noncomputable def vectorSub_computes : PolyComputes vectorSub := pointwise_computes BinaryRational.subWords_computes
lemma vectorSub_encode {n : ℕ} (u v : Fin n → ℚ) :
    vectorSub (pairBits (rowEncode u,rowEncode v))=rowEncode (u-v) := by
  simp only [vectorSub,rowEncode_eq,pointwise_ofFn,BinaryRational.subWords_pair,Pi.sub_apply]
noncomputable def vectorScale : List Bool → List Bool := mapWith BinaryRational.mulWords
noncomputable def vectorScale_computes : PolyComputes vectorScale := mapWith_computes BinaryRational.mulWords_computes
lemma vectorScale_encode {n : ℕ} (r : ℚ) (u : Fin n → ℚ) :
    vectorScale (pairBits (BinaryRational.encode r,rowEncode u))=rowEncode (r • u) := by
  simp only [vectorScale,rowEncode_eq,mapWith_ofFn,BinaryRational.mulWords_pair,Pi.smul_apply,smul_eq_mul]
noncomputable def matrixAdd : List Bool → List Bool := pointwise vectorAdd
noncomputable def matrixAdd_computes : PolyComputes matrixAdd := pointwise_computes vectorAdd_computes
lemma matrixAdd_encode {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    matrixAdd (pairBits (encode A,encode B))=encode (A+B) := by
  simp only [matrixAdd,encode,pointwise_ofFn,vectorAdd_encode]
  congr 1
noncomputable def matrixSub : List Bool → List Bool := pointwise vectorSub
noncomputable def matrixSub_computes : PolyComputes matrixSub := pointwise_computes vectorSub_computes
lemma matrixSub_encode {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    matrixSub (pairBits (encode A,encode B))=encode (A-B) := by
  simp only [matrixSub,encode,pointwise_ofFn,vectorSub_encode]
  congr 1
noncomputable def matrixScale : List Bool → List Bool := mapWith vectorScale
noncomputable def matrixScale_computes : PolyComputes matrixScale := mapWith_computes vectorScale_computes
lemma matrixScale_encode {n : ℕ} (r : ℚ) (A : Matrix (Fin n) (Fin n) ℚ) :
    matrixScale (pairBits (BinaryRational.encode r,encode A))=encode (r • A) := by
  simp only [matrixScale,encode,mapWith_ofFn,vectorScale_encode]
  congr 1
noncomputable def outerRow : List Bool → List Bool := vectorScale ∘ swapWords
noncomputable def outerRow_computes : PolyComputes outerRow := swapWords_computes.comp vectorScale_computes
noncomputable def outer : List Bool → List Bool := (mapWith outerRow) ∘ swapWords
noncomputable def outer_computes : PolyComputes outer := swapWords_computes.comp (mapWith_computes outerRow_computes)
lemma outer_encode {n : ℕ} (u v : Fin n → ℚ) :
    outer (pairBits (rowEncode u,rowEncode v))=encode (Matrix.vecMulVec u v) := by
  simp only [outer,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [rowEncode_eq u,mapWith_ofFn]
  simp only [outerRow,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits,
    vectorScale_encode,encode]
  rfl
noncomputable def dotRow : List Bool → List Bool := RationalArray.dotListsWords ∘ swapWords
noncomputable def dotRow_computes : PolyComputes dotRow := swapWords_computes.comp RationalArray.dotListsWords_computes
noncomputable def mulVec : List Bool → List Bool := (mapWith dotRow) ∘ swapWords
noncomputable def mulVec_computes : PolyComputes mulVec := swapWords_computes.comp (mapWith_computes dotRow_computes)
lemma mulVec_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    mulVec (pairBits (encode A,rowEncode v))=rowEncode (A *ᵥ v) := by
  simp only [mulVec,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits,
    encode,mapWith_ofFn,dotRow,Function.comp_apply,swapWords,extractPrefix_pairBits,discardPrefix_pairBits,
    dotListsWords_ofFn]
  simp only [rowEncode_eq]
  rfl
noncomputable def quadInput (x : List Bool) : List Bool := pairBits (discardPrefix x,mulVec x)
noncomputable def quadInput_computes : PolyComputes quadInput := discardPrefix_computes.pair mulVec_computes
noncomputable def quad : List Bool → List Bool := RationalArray.dotListsWords ∘ quadInput
noncomputable def quad_computes : PolyComputes quad := quadInput_computes.comp RationalArray.dotListsWords_computes
lemma quad_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    quad (pairBits (encode A,rowEncode v))=BinaryRational.encode (v ⬝ᵥ (A *ᵥ v)) := by
  simp only [quad,Function.comp_apply,quadInput,discardPrefix_pairBits,mulVec_encode,dotListsWords_ofFn]
  rfl
end RationalMatrix
end MetricKMedianRecovery.BitMachine

end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace RatOps
open BinaryRational
noncomputable def inv {f : List Bool → ℚ} (hf : PolyComputes (fun x=>encode (f x))) :
    PolyComputes (fun x=>encode ((f x)⁻¹)) := by
  have hh := hf.comp invWords_computes
  simpa only [Function.comp_def,invWords_encode] using hh
noncomputable def neg {f : List Bool → ℚ} (hf : PolyComputes (fun x=>encode (f x))) :
    PolyComputes (fun x=>encode (-f x)) := by
  have hh := hf.comp negWords_computes
  simpa only [Function.comp_def,negWords_encode] using hh
noncomputable def floor {f : List Bool → ℚ} (hf : PolyComputes (fun x=>encode (f x))) :
    PolyComputes (fun x=>encode ((⌊f x⌋:ℤ):ℚ)) := by
  have hi : PolyComputes (fun x=>Signed.encode (⌊f x⌋:ℤ)) := by
    have hh := hf.comp floorWords_computes
    simpa only [Function.comp_def,floorWords_encode] using hh
  have hh := hi.comp castIntWords_computes
  simpa only [Function.comp_def,castIntWords_encode] using hh
noncomputable def root {f : List Bool → ℚ} {d : List Bool → ℕ}
    (hf : PolyComputes (fun x=>encode (f x))) (hd : PolyComputes (fun x=>(d x).bits)) :
    PolyComputes (fun x=>encode (Ellipsoid.rationalRootUpper (d x) (f x))) := by
  have hh := (hf.pair hd).comp BinaryEllipsoidRoot.run_computes
  simpa only [Function.comp_def,BinaryEllipsoidRoot.run_encode] using hh
end RatOps
end MetricKMedianRecovery.BitMachine

end OAI

namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open scoped Matrix
namespace BinaryEllipsoidCut
open RationalMatrix

def pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) : List Bool :=
  pairBits (n.bits,pairBits (encode H,pairBits (rowEncode a,pairBits (rowEncode c,D.bits))))
def dim : List Bool → List Bool := extractPrefix
def rest : List Bool → List Bool := discardPrefix
def shape : List Bool → List Bool := extractPrefix ∘ rest
def rest₂ : List Bool → List Bool := discardPrefix ∘ rest
def direction : List Bool → List Bool := extractPrefix ∘ rest₂
def rest₃ : List Bool → List Bool := discardPrefix ∘ rest₂
def center : List Bool → List Bool := extractPrefix ∘ rest₃
def precision : List Bool → List Bool := discardPrefix ∘ rest₃
noncomputable def dim_computes : PolyComputes dim := extractPrefix_computes
noncomputable def rest_computes : PolyComputes rest := discardPrefix_computes
noncomputable def shape_computes : PolyComputes shape := rest_computes.comp extractPrefix_computes
noncomputable def rest₂_computes : PolyComputes rest₂ := rest_computes.comp discardPrefix_computes
noncomputable def direction_computes : PolyComputes direction := rest₂_computes.comp extractPrefix_computes
noncomputable def rest₃_computes : PolyComputes rest₃ := rest₂_computes.comp discardPrefix_computes
noncomputable def center_computes : PolyComputes center := rest₃_computes.comp extractPrefix_computes
noncomputable def precision_computes : PolyComputes precision := rest₃_computes.comp discardPrefix_computes
lemma dim_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    dim (pack H a c D)=n.bits := by simp only [dim,pack,extractPrefix_pairBits]
lemma shape_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    shape (pack H a c D)=encode H := by
  simp only [shape,Function.comp_apply,rest,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma direction_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    direction (pack H a c D)=rowEncode a := by
  simp only [direction,rest₂,Function.comp_apply,rest,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma center_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    center (pack H a c D)=rowEncode c := by
  simp only [center,rest₃,rest₂,Function.comp_apply,rest,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma precision_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    precision (pack H a c D)=D.bits := by
  simp only [precision,rest₃,rest₂,Function.comp_apply,rest,pack,discardPrefix_pairBits]

def haInput (x : List Bool) : List Bool := pairBits (shape x,direction x)
noncomputable def haInput_computes : PolyComputes haInput := shape_computes.pair direction_computes
noncomputable def haWords : List Bool → List Bool := mulVec ∘ haInput
noncomputable def haWords_computes : PolyComputes haWords := haInput_computes.comp mulVec_computes
noncomputable def quadWords : List Bool → List Bool := quad ∘ haInput
noncomputable def quadWords_computes : PolyComputes quadWords := haInput_computes.comp quad_computes
lemma haWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    haWords (pack H a c D)=rowEncode (H *ᵥ a) := by
  simp only [haWords,Function.comp_apply,haInput,shape_pack,direction_pack,mulVec_encode]
lemma quadWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    quadWords (pack H a c D)=BinaryRational.encode (Ellipsoid.rationalQuad H a) := by
  simp only [quadWords,Function.comp_apply,haInput,shape_pack,direction_pack,quad_encode,Ellipsoid.rationalQuad]

def dimension (x : List Bool) : ℚ := value (dim x)
noncomputable def dimension_computes : PolyComputes (fun x=>BinaryRational.encode (dimension x)) := RatOps.nat dim_computes
noncomputable def qvalue (x : List Bool) : ℚ := BinaryRational.decode (quadWords x)
noncomputable def qvalue_computes : PolyComputes (fun x=>BinaryRational.encode (qvalue x)) := RatOps.ofWords quadWords_computes

def coefA (x : List Bool) : List Bool := BinaryRational.encode (dimension x^2/(dimension x^2-1))
noncomputable def coefA_computes : PolyComputes coefA := by
  have hn := RatOps.mul dimension_computes dimension_computes
  have hh := RatOps.div hn (RatOps.sub hn (RatOps.const 1))
  change PolyComputes (fun x=>BinaryRational.encode (dimension x^2/(dimension x^2-1)))
  simpa only [pow_two] using hh
noncomputable def coefB (x : List Bool) : List Bool := BinaryRational.encode (2/((dimension x+1)*qvalue x))
noncomputable def coefB_computes : PolyComputes coefB :=
  RatOps.div (RatOps.const 2) (RatOps.mul (RatOps.add dimension_computes (RatOps.const 1)) qvalue_computes)
def coefInflate (x : List Bool) : List Bool := BinaryRational.encode (1/(1-1/(8*dimension x^2)))
noncomputable def coefInflate_computes : PolyComputes coefInflate := by
  have hn := RatOps.mul dimension_computes dimension_computes
  have hh := RatOps.div (RatOps.const 1) (RatOps.sub (RatOps.const 1)
    (RatOps.div (RatOps.const 1) (RatOps.mul (RatOps.const 8) hn)))
  change PolyComputes (fun x=>BinaryRational.encode (1/(1-1/(8*dimension x^2))))
  simpa only [pow_two] using hh

def rootPrecision (x : List Bool) : ℕ := 32*value (dim x)
noncomputable def rootPrecision_computes : PolyComputes (fun x=>(rootPrecision x).bits) := by
  have hh := NatOps.mul (const_computes (Nat.bits 32)) dim_computes
  change PolyComputes (fun x=>(32*value (dim x)).bits)
  simpa only [value_bits] using hh
noncomputable def root_computes : PolyComputes
    (fun x=>BinaryRational.encode (Ellipsoid.rationalRootUpper (rootPrecision x) (qvalue x))) :=
  RatOps.root qvalue_computes rootPrecision_computes
noncomputable def coefCenter (x : List Bool) : List Bool :=
  BinaryRational.encode (1/((dimension x+1)*Ellipsoid.rationalRootUpper (rootPrecision x) (qvalue x)))
noncomputable def coefCenter_computes : PolyComputes coefCenter :=
  RatOps.div (RatOps.const 1) (RatOps.mul (RatOps.add dimension_computes (RatOps.const 1)) root_computes)

noncomputable def scaledHaInput (x : List Bool) : List Bool := pairBits (coefCenter x,haWords x)
noncomputable def scaledHaInput_computes : PolyComputes scaledHaInput := coefCenter_computes.pair haWords_computes
noncomputable def scaledHa : List Bool → List Bool := vectorScale ∘ scaledHaInput
noncomputable def scaledHa_computes : PolyComputes scaledHa := scaledHaInput_computes.comp vectorScale_computes
noncomputable def centerInput (x : List Bool) : List Bool := pairBits (center x,scaledHa x)
noncomputable def centerInput_computes : PolyComputes centerInput := center_computes.pair scaledHa_computes
noncomputable def centerWords : List Bool → List Bool := vectorSub ∘ centerInput
noncomputable def centerWords_computes : PolyComputes centerWords := centerInput_computes.comp vectorSub_computes
lemma centerWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    centerWords (pack H a c D)=rowEncode (Ellipsoid.rationalStepCenter H a c) := by
  simp only [centerWords,Function.comp_apply,centerInput,center_pack,scaledHa,scaledHaInput,
    coefCenter,dimension,dim_pack,value_bits,rootPrecision,qvalue,quadWords_pack,
    BinaryRational.decode_encode,haWords_pack,vectorScale_encode,vectorSub_encode,
    Ellipsoid.rationalStepCenter,Fintype.card_fin]

noncomputable def outerInput (x : List Bool) : List Bool := pairBits (haWords x,haWords x)
noncomputable def outerInput_computes : PolyComputes outerInput := haWords_computes.pair haWords_computes
noncomputable def outerWords : List Bool → List Bool := outer ∘ outerInput
noncomputable def outerWords_computes : PolyComputes outerWords := outerInput_computes.comp outer_computes
noncomputable def scaledOuterInput (x : List Bool) : List Bool := pairBits (coefB x,outerWords x)
noncomputable def scaledOuterInput_computes : PolyComputes scaledOuterInput := coefB_computes.pair outerWords_computes
noncomputable def scaledOuter : List Bool → List Bool := matrixScale ∘ scaledOuterInput
noncomputable def scaledOuter_computes : PolyComputes scaledOuter := scaledOuterInput_computes.comp matrixScale_computes
noncomputable def differenceInput (x : List Bool) : List Bool := pairBits (shape x,scaledOuter x)
noncomputable def differenceInput_computes : PolyComputes differenceInput := shape_computes.pair scaledOuter_computes
noncomputable def difference : List Bool → List Bool := matrixSub ∘ differenceInput
noncomputable def difference_computes : PolyComputes difference := differenceInput_computes.comp matrixSub_computes
noncomputable def cutInput (x : List Bool) : List Bool := pairBits (coefA x,difference x)
noncomputable def cutInput_computes : PolyComputes cutInput := coefA_computes.pair difference_computes
noncomputable def cutWords : List Bool → List Bool := matrixScale ∘ cutInput
noncomputable def cutWords_computes : PolyComputes cutWords := cutInput_computes.comp matrixScale_computes
noncomputable def inflateInput (x : List Bool) : List Bool := pairBits (coefInflate x,cutWords x)
noncomputable def inflateInput_computes : PolyComputes inflateInput := coefInflate_computes.pair cutWords_computes
noncomputable def inflateWords : List Bool → List Bool := matrixScale ∘ inflateInput
noncomputable def inflateWords_computes : PolyComputes inflateWords := inflateInput_computes.comp matrixScale_computes
lemma inflateWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    inflateWords (pack H a c D)=encode (Ellipsoid.rationalInflatedShape H a) := by
  simp only [inflateWords,Function.comp_apply,inflateInput,coefInflate,dimension,dim_pack,value_bits,
    cutWords,cutInput,coefA,difference,differenceInput,shape_pack,scaledOuter,scaledOuterInput,
    coefB,qvalue,quadWords_pack,BinaryRational.decode_encode,outerWords,outerInput,haWords_pack,
    outer_encode,matrixScale_encode,matrixSub_encode,Ellipsoid.rationalInflatedShape,
    Ellipsoid.rationalCutShape,Fintype.card_fin]
end BinaryEllipsoidCut
end MetricKMedianRecovery.BitMachine

end OAI

namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
open scoped Matrix
namespace BinaryEllipsoidGrid
open RationalMatrix WordList

def pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  pairBits (n.bits,pairBits (D.bits,RationalMatrix.encode A))
def dim : List Bool → List Bool := extractPrefix
def rest : List Bool → List Bool := discardPrefix
def precision : List Bool → List Bool := extractPrefix ∘ rest
def shape : List Bool → List Bool := discardPrefix ∘ rest
noncomputable def dim_computes : PolyComputes dim := extractPrefix_computes
noncomputable def precision_computes : PolyComputes precision := discardPrefix_computes.comp extractPrefix_computes
noncomputable def shape_computes : PolyComputes shape := discardPrefix_computes.comp discardPrefix_computes
lemma dim_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : dim (pack D A)=n.bits := by
  simp only [dim,pack,extractPrefix_pairBits]
lemma precision_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : precision (pack D A)=D.bits := by
  simp only [precision,Function.comp_apply,rest,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma shape_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : shape (pack D A)=RationalMatrix.encode A := by
  simp only [shape,Function.comp_apply,rest,pack,discardPrefix_pairBits]

def ctx : List Bool → List Bool := extractPrefix ∘ extractPrefix
def row : List Bool → List Bool := discardPrefix ∘ extractPrefix
def col : List Bool → List Bool := discardPrefix
noncomputable def ctx_computes : PolyComputes ctx := extractPrefix_computes.comp extractPrefix_computes
noncomputable def row_computes : PolyComputes row := extractPrefix_computes.comp discardPrefix_computes
noncomputable def col_computes : PolyComputes col := discardPrefix_computes

def entryInput (x : List Bool) : List Bool := pairBits (pairBits (shape (ctx x),row x),col x)
noncomputable def entryInput_computes : PolyComputes entryInput :=
  ((ctx_computes.comp shape_computes).pair row_computes).pair col_computes
def entry : List Bool → List Bool := getEntry ∘ entryInput
noncomputable def entry_computes : PolyComputes entry := entryInput_computes.comp getEntry_computes
lemma entry_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    entry (pairBits (pairBits (pack D A,i.val.bits),j.val.bits))=BinaryRational.encode (A i j) := by
  simp only [entry,Function.comp_apply,entryInput,ctx,row,col,extractPrefix_pairBits,
    discardPrefix_pairBits,shape_pack,getEntry_encode]

def dimension (x : List Bool) : ℚ := value (dim (ctx x))
def scale (x : List Bool) : ℚ := value (precision (ctx x))
noncomputable def dimension_computes : PolyComputes (fun x=>BinaryRational.encode (dimension x)) :=
  RatOps.nat (ctx_computes.comp dim_computes)
noncomputable def scale_computes : PolyComputes (fun x=>BinaryRational.encode (scale x)) :=
  RatOps.nat (ctx_computes.comp precision_computes)
noncomputable def qvalue (x : List Bool) : ℚ := BinaryRational.decode (entry x)
noncomputable def qvalue_computes : PolyComputes (fun x=>BinaryRational.encode (qvalue x)) := RatOps.ofWords entry_computes
noncomputable def floorValue (x : List Bool) : ℚ := (⌊scale x*qvalue x⌋:ℤ)/scale x
noncomputable def floorValue_computes : PolyComputes (fun x=>BinaryRational.encode (floorValue x)) :=
  RatOps.div (RatOps.floor (RatOps.mul scale_computes qvalue_computes)) scale_computes
def diagonal (x : List Bool) : ℚ := dimension x/scale x
noncomputable def diagonal_computes : PolyComputes (fun x=>BinaryRational.encode (diagonal x)) :=
  RatOps.div dimension_computes scale_computes
noncomputable def entryWords (x : List Bool) : List Bool :=
  if value (row x)≤value (col x) then
    if value (col x)≤value (row x) then BinaryRational.encode (floorValue x+diagonal x)
    else BinaryRational.encode (floorValue x)
  else BinaryRational.encode (floorValue x)
noncomputable def entryWords_computes : PolyComputes entryWords := by
  have hh := (NatOps.le row_computes col_computes).cond
    ((NatOps.le col_computes row_computes).cond (RatOps.add floorValue_computes diagonal_computes)
      floorValue_computes) floorValue_computes
  unfold entryWords
  simpa only [decide_eq_true_eq] using hh
lemma entryWords_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    entryWords (pairBits (pairBits (pack D A,i.val.bits),j.val.bits))=
      BinaryRational.encode (Ellipsoid.gridShape D A i j) := by
  simp only [entryWords,floorValue,qvalue,entry_pack,BinaryRational.decode_encode,diagonal,
    dimension,scale,ctx,row,col,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,
    dim_pack,precision_pack,value_bits,Ellipsoid.gridShape,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Ellipsoid.gridMatrix,Ellipsoid.gridFloor,Fintype.card_fin]
  by_cases h : i=j
  · subst j
    simp only [le_refl,ite_true,Matrix.one_apply_eq,mul_one]
  · have hv : i.val≠j.val := fun hh=>h (Fin.ext hh)
    simp only [Matrix.one_apply_ne h,mul_zero,add_zero]
    split_ifs with hj hi
    · omega
    · rfl
    · rfl

noncomputable def rowInput (x : List Bool) : List Bool := pairBits (x,Indices.run (shape (extractPrefix x)))
noncomputable def rowInput_computes : PolyComputes rowInput :=
  id_computes.pair ((extractPrefix_computes.comp shape_computes).comp Indices.run_computes)
noncomputable def rowWords : List Bool → List Bool := (mapWith entryWords) ∘ rowInput
noncomputable def rowWords_computes : PolyComputes rowWords := rowInput_computes.comp (mapWith_computes entryWords_computes)
lemma rowWords_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    rowWords (pairBits (pack D A,i.val.bits))=rowEncode (Ellipsoid.gridShape D A i) := by
  have hi := indices_ofFn (fun i=>rowEncode (A i))
  change Indices.run (RationalMatrix.encode A)=_ at hi
  simp only [rowWords,Function.comp_apply,rowInput,extractPrefix_pairBits,shape_pack,hi,
    mapWith_ofFn,entryWords_pack,rowEncode_eq]

noncomputable def runInput (x : List Bool) : List Bool := pairBits (x,Indices.run (shape x))
noncomputable def runInput_computes : PolyComputes runInput :=
  id_computes.pair (shape_computes.comp Indices.run_computes)
noncomputable def run : List Bool → List Bool := (mapWith rowWords) ∘ runInput
noncomputable def run_computes : PolyComputes run := runInput_computes.comp (mapWith_computes rowWords_computes)
lemma run_pack {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    run (pack D A)=RationalMatrix.encode (Ellipsoid.gridShape D A) := by
  have hi := indices_ofFn (fun i=>rowEncode (A i))
  change Indices.run (RationalMatrix.encode A)=_ at hi
  simp only [run,Function.comp_apply,runInput,shape_pack,hi,mapWith_ofFn,rowWords_pack]
  rfl
end BinaryEllipsoidGrid
namespace BinaryEllipsoidCut
noncomputable def gridInput (x : List Bool) : List Bool := pairBits (dim x,pairBits (precision x,inflateWords x))
noncomputable def gridInput_computes : PolyComputes gridInput := dim_computes.pair (precision_computes.pair inflateWords_computes)
noncomputable def shapeWords : List Bool → List Bool := BinaryEllipsoidGrid.run ∘ gridInput
noncomputable def shapeWords_computes : PolyComputes shapeWords := gridInput_computes.comp BinaryEllipsoidGrid.run_computes
lemma shapeWords_pack {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (a c : Fin n → ℚ) (D : ℕ) :
    shapeWords (pack H a c D)=RationalMatrix.encode (Ellipsoid.rationalStepShape D H a) := by
  simp only [shapeWords,Function.comp_apply,gridInput,dim_pack,precision_pack,inflateWords_pack]
  exact BinaryEllipsoidGrid.run_pack D (Ellipsoid.rationalInflatedShape H a)
end BinaryEllipsoidCut
end MetricKMedianRecovery.BitMachine

end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine

open WordOperations BinaryArithmetic RationalLinearFeasibility
namespace BinaryEllipsoidAdvance
open Ellipsoid RationalMatrix
open scoped Matrix

def stateEncode {n : ℕ} (S : State n) : List Bool := pairBits (encode S.shape,rowEncode S.center)
def pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) : List Bool :=
  pairBits (n.bits,pairBits (D.bits,pairBits (BinaryRow.rowsEncode rs,stateEncode S)))
def dim : List Bool → List Bool := extractPrefix
def rest : List Bool → List Bool := discardPrefix
def precision : List Bool → List Bool := extractPrefix ∘ rest
def rest₂ : List Bool → List Bool := discardPrefix ∘ rest
def rows : List Bool → List Bool := extractPrefix ∘ rest₂
def stored : List Bool → List Bool := discardPrefix ∘ rest₂
def shape : List Bool → List Bool := extractPrefix ∘ stored
def center : List Bool → List Bool := discardPrefix ∘ stored
noncomputable def dim_computes : PolyComputes dim := extractPrefix_computes
noncomputable def precision_computes : PolyComputes precision := discardPrefix_computes.comp extractPrefix_computes
noncomputable def rest₂_computes : PolyComputes rest₂ := discardPrefix_computes.comp discardPrefix_computes
noncomputable def rows_computes : PolyComputes rows := rest₂_computes.comp extractPrefix_computes
noncomputable def stored_computes : PolyComputes stored := rest₂_computes.comp discardPrefix_computes
noncomputable def shape_computes : PolyComputes shape := stored_computes.comp extractPrefix_computes
noncomputable def center_computes : PolyComputes center := stored_computes.comp discardPrefix_computes
lemma dim_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) : dim (pack D rs S)=n.bits := by
  simp only [dim,pack,extractPrefix_pairBits]
lemma precision_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) : precision (pack D rs S)=D.bits := by
  simp only [precision,rest,Function.comp_apply,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma rows_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) : rows (pack D rs S)=BinaryRow.rowsEncode rs := by
  simp only [rows,rest₂,rest,Function.comp_apply,pack,extractPrefix_pairBits,discardPrefix_pairBits]
lemma stored_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) : stored (pack D rs S)=stateEncode S := by
  simp only [stored,rest₂,rest,Function.comp_apply,pack,discardPrefix_pairBits]
lemma shape_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) : shape (pack D rs S)=encode S.shape := by
  simp only [shape,Function.comp_apply,stored_pack,stateEncode,extractPrefix_pairBits]
lemma center_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) : center (pack D rs S)=rowEncode S.center := by
  simp only [center,Function.comp_apply,stored_pack,stateEncode,discardPrefix_pairBits]
noncomputable def found (x : List Bool) : List Bool := BinaryRow.run (pairBits (center x,rows x))
noncomputable def found_computes : PolyComputes found := (center_computes.pair rows_computes).comp BinaryRow.run_computes
lemma found_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) :
    found (pack D rs S)=WordList.Find.optionEncode ((badRow rs S.center).map BinaryRow.encode) := by
  simp only [found,center_pack,rows_pack,BinaryRow.run_pack]
noncomputable def direction (x : List Bool) : List Bool := extractPrefix (found x).tail
noncomputable def direction_computes : PolyComputes direction :=
  (found_computes.comp tail_computes).comp extractPrefix_computes
lemma direction_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) (r : Row n)
    (h : badRow rs S.center=some r) : direction (pack D rs S)=rowEncode r.coeff := by
  simp only [direction,found_pack,h,Option.map_some,WordList.Find.optionEncode,List.tail_cons,
    BinaryRow.encode,extractPrefix_pairBits]

noncomputable def normWords (x : List Bool) : List Bool :=
  RationalArray.dotListsWords (pairBits (direction x,direction x))
noncomputable def normWords_computes : PolyComputes normWords :=
  (direction_computes.pair direction_computes).comp RationalArray.dotListsWords_computes
noncomputable def zeroDirection (x : List Bool) : Bool := decide (BinaryRational.decode (normWords x)≤0)
noncomputable def zeroDirection_computes : PolyComputes (fun x=>[zeroDirection x]) := by
  have hh := ((RatOps.ofWords normWords_computes).pair (RatOps.const 0)).comp BinaryRational.leWords_computes
  simpa only [zeroDirection,Function.comp_def,BinaryRational.leWords_pair] using hh
lemma normWords_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) (r : Row n)
    (h : badRow rs S.center=some r) :
    normWords (pack D rs S)=BinaryRational.encode (r.coeff ⬝ᵥ r.coeff) := by
  simp only [normWords,direction_pack D rs S r h,RationalMatrix.dotListsWords_ofFn]
  rfl
lemma zeroDirection_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) (r : Row n)
    (h : badRow rs S.center=some r) : zeroDirection (pack D rs S)=decide (r.coeff=0) := by
  rw [zeroDirection,normWords_pack D rs S r h,BinaryRational.decode_encode]
  congr 1
  have hn : (0:ℚ)≤r.coeff ⬝ᵥ r.coeff := by
    unfold dotProduct
    exact Finset.sum_nonneg (fun i _=>mul_self_nonneg (r.coeff i))
  exact propext ⟨fun hh=>dotProduct_self_eq_zero.mp (le_antisymm hh hn),
    fun hh=>by rw [hh,dotProduct_zero]⟩

noncomputable def cutInput (x : List Bool) : List Bool :=
  pairBits (dim x,pairBits (shape x,pairBits (direction x,pairBits (center x,precision x))))
noncomputable def cutInput_computes : PolyComputes cutInput :=
  dim_computes.pair (shape_computes.pair (direction_computes.pair (center_computes.pair precision_computes)))
lemma cutInput_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) (r : Row n)
    (h : badRow rs S.center=some r) : cutInput (pack D rs S)=BinaryEllipsoidCut.pack S.shape r.coeff S.center D := by
  simp only [cutInput,dim_pack,shape_pack,direction_pack D rs S r h,center_pack,precision_pack,BinaryEllipsoidCut.pack]
noncomputable def updated (x : List Bool) : List Bool :=
  pairBits (BinaryEllipsoidCut.shapeWords (cutInput x),BinaryEllipsoidCut.centerWords (cutInput x))
noncomputable def updated_computes : PolyComputes updated := by
  unfold updated
  simpa only [Function.comp_def] using
    (cutInput_computes.comp BinaryEllipsoidCut.shapeWords_computes).pair
      (cutInput_computes.comp BinaryEllipsoidCut.centerWords_computes)
noncomputable def nextState (x : List Bool) : List Bool :=
  if found x=[] then stored x else if zeroDirection x then stored x else updated x
noncomputable def nextState_computes : PolyComputes nextState := by
  have hh := (found_computes.comp isEmpty_computes).cond stored_computes
    (zeroDirection_computes.cond stored_computes updated_computes)
  unfold nextState
  simpa only [Function.comp_def,decide_eq_true_eq] using hh
lemma nextState_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) :
    nextState (pack D rs S)=stateEncode (advance D rs S) := by
  unfold nextState advance
  rw [found_pack,stored_pack]
  cases h : badRow rs S.center with
  | none => simp only [Option.map_none,WordList.Find.optionEncode,ite_true]
  | some r =>
    simp only [Option.map_some,WordList.Find.optionEncode,reduceCtorEq,ite_false,
      zeroDirection_pack D rs S r h,decide_eq_true_eq]
    split_ifs with hz
    · rfl
    · simp only [updated,cutInput_pack D rs S r h,BinaryEllipsoidCut.shapeWords_pack,
        BinaryEllipsoidCut.centerWords_pack,stateEncode]
noncomputable def run (x : List Bool) : List Bool :=
  pairBits (dim x,pairBits (precision x,pairBits (rows x,nextState x)))
noncomputable def run_computes : PolyComputes run :=
  dim_computes.pair (precision_computes.pair (rows_computes.pair nextState_computes))
lemma run_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) :
    run (pack D rs S)=pack D rs (advance D rs S) := by
  simp only [run,dim_pack,precision_pack,rows_pack,nextState_pack]
  rfl
lemma iterate_pack {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) (t : ℕ) :
    run^[t] (pack D rs S)=pack D rs (Ellipsoid.iterate D rs S t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',ih,run_pack]; rfl
end BinaryEllipsoidAdvance
end MetricKMedianRecovery.BitMachine

end OAI

#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.getRow
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.getRow_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.getRow_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.entryInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.entryInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.getEntry
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.getEntry_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.getEntry_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.Signed.signed_ediv_nat
#print axioms OAI.MetricKMedianRecovery.BitMachine.Signed.divNatWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.Signed.divNatWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.Signed.divNatWords_spec
#print axioms OAI.MetricKMedianRecovery.BitMachine.Signed.divisionNat
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.floorWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.floorWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.floorWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.floor
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.ceilWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.ceilWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.ceilWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryRational.ceil
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.next
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.interval
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.Bracket
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.initial_bracket
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.next_bracket
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.interval_bracket
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.next_width
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.interval_width
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.interval_correct
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.low
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.high
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.low_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.high_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.middle
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.middle_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.leftCase
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.rightCase
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.leftCase_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.rightCase_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.step
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.step_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.step_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.iterate_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.length_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.iterate_length
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.startWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.startWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.startWords_bits
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.run_bits
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinarySqrt.sqrt
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.numAbs
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.den
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.precision
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.numAbs_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.den_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.precision_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.radicand
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.radicand_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.upper
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.upper_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.denom
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.denom_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.rawWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.rawWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.run_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidRoot.rationalRootUpper
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.pointwise
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.pointwise_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.zip_ofFn
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.pointwise_ofFn
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.vectorAdd
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.vectorAdd_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.vectorAdd_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.vectorSub
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.vectorSub_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.vectorSub_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.vectorScale
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.vectorScale_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.vectorScale_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixAdd
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixAdd_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixAdd_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixSub
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixSub_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixSub_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixScale
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixScale_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixScale_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.outerRow
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.outerRow_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.outer
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.outer_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.outer_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.dotRow
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.dotRow_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulVec
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulVec_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.mulVec_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.quadInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.quadInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.quad
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.quad_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.quad_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RatOps.inv
#print axioms OAI.MetricKMedianRecovery.BitMachine.RatOps.neg
#print axioms OAI.MetricKMedianRecovery.BitMachine.RatOps.floor
#print axioms OAI.MetricKMedianRecovery.BitMachine.RatOps.root
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.dim
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.rest
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.shape
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.rest₂
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.direction
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.rest₃
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.center
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.precision
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.dim_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.rest_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.shape_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.rest₂_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.direction_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.rest₃_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.center_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.precision_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.dim_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.shape_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.direction_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.center_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.precision_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.haInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.haInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.haWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.haWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.quadWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.quadWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.haWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.quadWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.dimension
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.dimension_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.qvalue
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.qvalue_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.coefA
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.coefA_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.coefB
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.coefB_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.coefInflate
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.coefInflate_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.rootPrecision
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.rootPrecision_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.root_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.coefCenter
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.coefCenter_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.scaledHaInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.scaledHaInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.scaledHa
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.scaledHa_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.centerInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.centerInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.centerWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.centerWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.centerWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.outerInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.outerInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.outerWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.outerWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.scaledOuterInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.scaledOuterInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.scaledOuter
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.scaledOuter_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.differenceInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.differenceInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.difference
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.difference_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.cutInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.cutInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.cutWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.cutWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.inflateInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.inflateInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.inflateWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.inflateWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.inflateWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.dim
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.rest
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.precision
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.shape
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.dim_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.precision_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.shape_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.dim_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.precision_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.shape_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.ctx
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.col
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.ctx_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.row_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.col_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.entryInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.entryInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.entry
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.entry_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.entry_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.dimension
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.scale
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.dimension_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.scale_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.qvalue
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.qvalue_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.floorValue
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.floorValue_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.diagonal
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.diagonal_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.entryWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.entryWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.entryWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.rowInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.rowInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.rowWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.rowWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.rowWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.runInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.runInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidGrid.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.gridInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.gridInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.shapeWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.shapeWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidCut.shapeWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.stateEncode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.dim
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.rest
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.precision
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.rest₂
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.rows
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.stored
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.shape
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.center
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.dim_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.precision_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.rest₂_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.rows_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.stored_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.shape_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.center_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.dim_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.precision_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.rows_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.stored_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.shape_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.center_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.found
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.found_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.found_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.direction
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.direction_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.direction_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.normWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.normWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.zeroDirection
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.zeroDirection_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.normWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.zeroDirection_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.cutInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.cutInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.cutInput_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.updated
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.updated_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.nextState
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.nextState_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.nextState_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidAdvance.iterate_pack
