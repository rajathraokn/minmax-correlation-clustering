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
import PRay

namespace OAI

namespace MetricKMedianRecovery.BitMachine

section
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid
namespace BinaryEllipsoidInitial
open RationalMatrix WordList

def pack (n : ℕ) (q : ℚ) : List Bool := pairBits (List.replicate n true,BinaryRational.encode q)
def dummy (u : List Bool) : List Bool := repeatWords (pairBits (u,[]))
noncomputable def dummy_computes : PolyComputes dummy :=
  (id_computes.pair (const_computes [])).comp repeatWords_computes
lemma dummy_replicate (n : ℕ) : dummy (List.replicate n true)=encode (List.ofFn (fun _ : Fin n=>([]:List Bool))) := by
  rw [dummy,repeatWords_ofFn]
noncomputable def indices : List Bool → List Bool := Indices.run ∘ dummy
noncomputable def indices_computes : PolyComputes indices := dummy_computes.comp Indices.run_computes
lemma indices_replicate (n : ℕ) : indices (List.replicate n true)=WordList.encode (List.ofFn (fun i : Fin n=>i.val.bits)) := by
  rw [indices,Function.comp_apply,dummy_replicate,indices_ofFn]

def ctx : List Bool → List Bool := extractPrefix ∘ extractPrefix
def row : List Bool → List Bool := discardPrefix ∘ extractPrefix
def col : List Bool → List Bool := discardPrefix
noncomputable def ctx_computes : PolyComputes ctx := extractPrefix_computes.comp extractPrefix_computes
noncomputable def row_computes : PolyComputes row := extractPrefix_computes.comp discardPrefix_computes
noncomputable def col_computes : PolyComputes col := discardPrefix_computes

def entryWords (x : List Bool) : List Bool :=
  if value (row x)≤value (col x) then
    if value (col x)≤value (row x) then discardPrefix (ctx x) else BinaryRational.encode 0
  else BinaryRational.encode 0
noncomputable def entryWords_computes : PolyComputes entryWords := by
  unfold entryWords
  have hh := (NatOps.le row_computes col_computes).cond
    ((NatOps.le col_computes row_computes).cond (ctx_computes.comp discardPrefix_computes)
      (const_computes (BinaryRational.encode 0))) (const_computes (BinaryRational.encode 0))
  simpa only [entryWords,Function.comp_def,decide_eq_true_eq] using hh
lemma entryWords_pack (n : ℕ) (q : ℚ) (i j : Fin n) :
    entryWords (pairBits (pairBits (pack n q,i.val.bits),j.val.bits))=
      BinaryRational.encode ((q • (1:Matrix (Fin n) (Fin n) ℚ)) i j) := by
  simp only [entryWords,ctx,row,col,Function.comp_apply,extractPrefix_pairBits,discardPrefix_pairBits,
    pack,value_bits,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases hij : i=j
  · subst j; simp
  · have hh : i.val≠j.val := fun h=>hij (Fin.ext h)
    split_ifs <;> simp_all; omega

noncomputable def rowInput (x : List Bool) : List Bool :=
  pairBits (x,indices (extractPrefix (extractPrefix x)))
noncomputable def rowInput_computes : PolyComputes rowInput :=
  id_computes.pair ((extractPrefix_computes.comp extractPrefix_computes).comp indices_computes)
noncomputable def rowWords : List Bool → List Bool := mapWith entryWords ∘ rowInput
noncomputable def rowWords_computes : PolyComputes rowWords :=
  rowInput_computes.comp (mapWith_computes entryWords_computes)
lemma rowWords_pack (n : ℕ) (q : ℚ) (i : Fin n) :
    rowWords (pairBits (pack n q,i.val.bits))=
      rowEncode ((q • (1:Matrix (Fin n) (Fin n) ℚ)) i) := by
  simp only [rowWords,Function.comp_apply,rowInput,extractPrefix_pairBits,pack,indices_replicate,mapWith_ofFn]
  change WordList.encode (List.ofFn (fun j=>entryWords (pairBits (pairBits (pack n q,i.val.bits),j.val.bits))))=_
  simp only [entryWords_pack,rowEncode_eq]

noncomputable def runInput (x : List Bool) : List Bool := pairBits (x,indices (extractPrefix x))
noncomputable def runInput_computes : PolyComputes runInput :=
  id_computes.pair (extractPrefix_computes.comp indices_computes)
noncomputable def run : List Bool → List Bool := mapWith rowWords ∘ runInput
noncomputable def run_computes : PolyComputes run := runInput_computes.comp (mapWith_computes rowWords_computes)
lemma run_pack (n : ℕ) (q : ℚ) : run (pack n q)=
    RationalMatrix.encode (q • (1:Matrix (Fin n) (Fin n) ℚ)) := by
  simp only [run,Function.comp_apply,runInput,pack,extractPrefix_pairBits,indices_replicate,mapWith_ofFn]
  change WordList.encode (List.ofFn (fun i=>rowWords (pairBits (pack n q,i.val.bits))))=_
  simp only [rowWords_pack,RationalMatrix.encode]

def zeroVector (x : List Bool) : List Bool := repeatWords (pairBits (x,BinaryRational.encode 0))
noncomputable def zeroVector_computes : PolyComputes zeroVector :=
  (id_computes.pair (const_computes (BinaryRational.encode 0))).comp repeatWords_computes
lemma zeroVector_replicate (n : ℕ) : zeroVector (List.replicate n true)=rowEncode (0 : Fin n → ℚ) := by
  simp only [zeroVector,repeatWords_ofFn,rowEncode_eq,Pi.zero_apply]
end BinaryEllipsoidInitial
end
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid RationalHeight
namespace BinaryEllipsoidIteration
open RationalMatrix BinaryEllipsoidAdvance

def pack (n T R : ℕ) (rs : List (Row n)) : List Bool :=
  pairBits (List.replicate T true,pairBits (R.bits,
    BinaryEllipsoidAdvance.pack (gridDenominator n T) rs (Ellipsoid.initialState n (R:ℚ))))
lemma pack_length (n T R : ℕ) (rs : List (Row n)) :
    (pack n T R rs).length=2*T+2*R.bits.length+
      (BinaryEllipsoidAdvance.pack (gridDenominator n T) rs (Ellipsoid.initialState n (R:ℚ))).length+2 := by
  simp only [pack,pairBits_length,List.length_replicate]; omega
lemma advance_pack_length {n : ℕ} (D : ℕ) (rs : List (Row n)) (S : State n) :
    (BinaryEllipsoidAdvance.pack D rs S).length=
      2*n.bits.length+2*D.bits.length+2*(BinaryRow.rowsEncode rs).length+
        2*(RationalMatrix.encode S.shape).length+(rowEncode S.center).length+4 := by
  simp only [BinaryEllipsoidAdvance.pack,stateEncode,pairBits_length]; omega
lemma coeff_length {n : ℕ} {rs : List (Row n)} {r : Row n} (hr : r∈rs) (i : Fin n) :
    (BinaryRational.encode (r.coeff i)).length≤(BinaryRow.rowsEncode rs).length := by
  have h₁ := WordList.length_member_le_encode (List.mem_ofFn.mpr ⟨i,rfl⟩ :
    BinaryRational.encode (r.coeff i)∈List.ofFn (fun j=>BinaryRational.encode (r.coeff j)))
  rw [←rowEncode_eq] at h₁
  have h₂ := WordList.length_member_le_encode (List.mem_map.mpr ⟨r,hr,rfl⟩ :
    BinaryRow.encode r∈rs.map BinaryRow.encode)
  change (BinaryRow.encode r).length≤(BinaryRow.rowsEncode rs).length at h₂
  simp only [BinaryRow.encode,pairBits_length] at h₂
  omega

lemma input_bounds (n T R : ℕ) (rs : List (Row n)) :
    let L := (pack n T R rs).length
    n≤ L ∧ T≤ L ∧ R≤2^L ∧
    (∀ r∈rs,∀ i,Height (r.coeff i) L) ∧
    2*n.bits.length+2*(gridDenominator n T).bits.length+2*(BinaryRow.rowsEncode rs).length+4≤ L := by
  dsimp only
  have hl := pack_length n T R rs
  have hp := advance_pack_length (gridDenominator n T) rs (Ellipsoid.initialState n (R:ℚ))
  have hn := RationalMatrix.dimension_bound (Ellipsoid.initialState n (R:ℚ)).shape
  have hR : R≤2^(pack n T R rs).length := by
    apply Nat.le_of_lt
    apply Nat.size_le.mp
    rw [←Nat.size_eq_bits_len]
    omega
  refine ⟨by omega,by omega,hR,?_,by omega⟩
  intro r hr i
  exact (BinaryRational.input_height (r.coeff i)).mono ((coeff_length hr i).trans (by omega))

noncomputable def shapePoly : Polynomial ℕ := Polynomial.X+2*Polynomial.X+(4+3*Polynomial.X+2*(Polynomial.X+1))
noncomputable def vectorPoly : Polynomial ℕ := Polynomial.X*(shapePoly+Polynomial.X+1)
noncomputable def quadPoly : Polynomial ℕ := Polynomial.X*(Polynomial.X+vectorPoly+1)
noncomputable def incrementPoly : Polynomial ℕ := Polynomial.X+1+(2*quadPoly+2*(5+Polynomial.X)+1)+vectorPoly
noncomputable def centerPoly : Polynomial ℕ := Polynomial.X*(incrementPoly+1)
noncomputable def storagePoly : Polynomial ℕ :=
  10*(Polynomial.X+1)+2*Polynomial.X*(2*(Polynomial.X*(6*shapePoly+14))+2)+Polynomial.X*(6*centerPoly+14)
lemma shapePoly_eval (L : ℕ) : shapePoly.eval L=storedShapeHeight L L L := by
  simp only [shapePoly,storedShapeHeight,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]
lemma incrementPoly_eval (L : ℕ) : incrementPoly.eval L=incrementHeight L (storedShapeHeight L L L) L := by
  simp only [incrementPoly,quadPoly,vectorPoly,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one,shapePoly_eval,
    incrementHeight,rootHeight,quadHeight,vectorHeight]
lemma centerPoly_eval (L : ℕ) : centerPoly.eval L=L*(incrementHeight L (storedShapeHeight L L L) L+1) := by
  simp only [centerPoly,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,incrementPoly_eval]
lemma storagePoly_eval (L : ℕ) : storagePoly.eval L=
    10*(L+1)+2*L*(2*(L*(6*shapePoly.eval L+14))+2)+L*(6*centerPoly.eval L+14) := by
  simp only [storagePoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one]
lemma shape_mono {n T r L : ℕ} (hn : n≤ L) (hT : T≤ L) (hr : r≤ L) :
    storedShapeHeight n T r≤ storedShapeHeight L L L := by
  unfold storedShapeHeight
  omega
lemma increment_mono {n h a N H A : ℕ} (hn : n≤ N) (hh : h≤ H) (ha : a≤ A) :
    incrementHeight n h a≤ incrementHeight N H A := by
  unfold incrementHeight rootHeight quadHeight vectorHeight
  gcongr
lemma vector_encode_height {n b : ℕ} (v : Fin n → ℚ) (hv : ∀ i,Height (v i) b) :
    (rowEncode v).length≤ n*(6*b+14) := by
  rw [rowEncode_eq]
  have hh := WordList.encode_le_bound (List.ofFn (fun i=>BinaryRational.encode (v i))) (3*b+6) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact BinaryRational.encode_height (hv i))
  simp only [List.length_ofFn] at hh
  convert hh using 1; ring

lemma iterate_length_bound (n T R : ℕ) (rs : List (Row n)) (hn : 2≤ n) (hR : 1≤ R)
    (t : ℕ) (ht : t≤ T) :
    (BinaryEllipsoidAdvance.pack (gridDenominator n T) rs
      (Ellipsoid.iterate (gridDenominator n T) rs (Ellipsoid.initialState n (R:ℚ)) t)).length≤
        storagePoly.eval (pack n T R rs).length := by
  let L := (pack n T R rs).length
  obtain ⟨hnL,hTL,hRL,hrows,hstatic⟩ := input_bounds n T R rs
  change n≤ L at hnL
  change T≤ L at hTL
  change R≤2^L at hRL
  change ∀ r∈rs,∀ i,Height (r.coeff i) L at hrows
  change _≤ L at hstatic
  have hs := iterate_shape_Height n T R L rs hn hR hRL t ht
  have hc := iterate_center_height n T R L L rs hn hR hRL hrows t ht
  have hm : storedShapeHeight n T L≤ shapePoly.eval L := by
    rw [shapePoly_eval]
    exact shape_mono hnL hTL le_rfl
  have hcm : t*(incrementHeight n (storedShapeHeight n T L) L+1)≤ centerPoly.eval L := by
    rw [centerPoly_eval]
    exact Nat.mul_le_mul (ht.trans hTL) (Nat.add_le_add_right
      (increment_mono hnL (shape_mono hnL hTL le_rfl) le_rfl) 1)
  have hshape := RationalMatrix.encode_height (Ellipsoid.iterate (gridDenominator n T) rs
      (Ellipsoid.initialState n (R:ℚ)) t).shape (fun i j=>(hs i j).mono hm)
  have hcenc := vector_encode_height (Ellipsoid.iterate (gridDenominator n T) rs
      (Ellipsoid.initialState n (R:ℚ)) t).center (fun i=>(hc i).mono hcm)
  have hm' : n*(2*(n*(6*shapePoly.eval L+14))+2)≤ L*(2*(L*(6*shapePoly.eval L+14))+2) := by gcongr
  have hc' : n*(6*centerPoly.eval L+14)≤ L*(6*centerPoly.eval L+14) := Nat.mul_le_mul_right _ hnL
  rw [advance_pack_length,storagePoly_eval]
  change _≤10*(L+1)+2*L*(2*(L*(6*shapePoly.eval L+14))+2)+L*(6*centerPoly.eval L+14)
  have ha := hshape.trans hm'
  have hb := hcenc.trans hc'
  simp only [Nat.mul_assoc]
  omega

noncomputable def boundCounter : PolynomialCounter storagePoly := PolynomialCounter.choose storagePoly
noncomputable def prepared (x : List Bool) : List Bool :=
  pairBits (extractPrefix x,pairBits (boundCounter.word x,discardPrefix (discardPrefix x)))
noncomputable def prepared_computes : PolyComputes prepared :=
  extractPrefix_computes.pair (boundCounter.computes.pair (discardPrefix_computes.comp discardPrefix_computes))
noncomputable def run : List Bool → List Bool := BoundedIteration.run BinaryEllipsoidAdvance.run ∘ prepared
noncomputable def run_computes : PolyComputes run :=
  prepared_computes.comp (BoundedIteration.run_computes BinaryEllipsoidAdvance.run_computes)
lemma run_pack (n T R : ℕ) (rs : List (Row n)) (hn : 2≤ n) (hR : 1≤ R) :
    run (pack n T R rs)=BinaryEllipsoidAdvance.pack (gridDenominator n T) rs
      (Ellipsoid.iterate (gridDenominator n T) rs (Ellipsoid.initialState n (R:ℚ)) T) := by
  unfold run
  simp only [Function.comp_apply,prepared,pack,extractPrefix_pairBits,discardPrefix_pairBits]
  rw [BoundedIteration.run_eq]
  · simp only [List.length_replicate,BinaryEllipsoidAdvance.iterate_pack]
  · intro j hj
    simp only [List.length_replicate] at hj
    rw [BinaryEllipsoidAdvance.iterate_pack,boundCounter.word_length]
    exact iterate_length_bound n T R rs hn hR j hj
end BinaryEllipsoidIteration
end MetricKMedianRecovery.BitMachine

end OAI

namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid
open UnaryResources
namespace BinaryWeakSolve
open RationalMatrix

def pack (n p s R : ℕ) (rs : List (Row n)) : List Bool :=
  pairBits (List.replicate n true,pairBits (List.replicate p true,
    pairBits (List.replicate s true,pairBits (R.bits,BinaryRow.rowsEncode rs))))
def nword : List Bool → List Bool := extractPrefix
def rest₁ : List Bool → List Bool := discardPrefix
def rest₂ : List Bool → List Bool := discardPrefix ∘ rest₁
def rest₃ : List Bool → List Bool := discardPrefix ∘ rest₂
def pword : List Bool → List Bool := extractPrefix ∘ rest₁
def sword : List Bool → List Bool := extractPrefix ∘ rest₂
def radius : List Bool → List Bool := extractPrefix ∘ rest₃
def rows : List Bool → List Bool := discardPrefix ∘ rest₃
noncomputable def nword_computes : PolyComputes nword := extractPrefix_computes
noncomputable def rest₁_computes : PolyComputes rest₁ := discardPrefix_computes
noncomputable def rest₂_computes : PolyComputes rest₂ := rest₁_computes.comp discardPrefix_computes
noncomputable def rest₃_computes : PolyComputes rest₃ := rest₂_computes.comp discardPrefix_computes
noncomputable def pword_computes : PolyComputes pword := rest₁_computes.comp extractPrefix_computes
noncomputable def sword_computes : PolyComputes sword := rest₂_computes.comp extractPrefix_computes
noncomputable def radius_computes : PolyComputes radius := rest₃_computes.comp extractPrefix_computes
noncomputable def rows_computes : PolyComputes rows := rest₃_computes.comp discardPrefix_computes
lemma projections_pack (n p s R : ℕ) (rs : List (Row n)) :
    nword (pack n p s R rs)=List.replicate n true ∧
    pword (pack n p s R rs)=List.replicate p true ∧
    sword (pack n p s R rs)=List.replicate s true ∧
    radius (pack n p s R rs)=R.bits ∧ rows (pack n p s R rs)=BinaryRow.rowsEncode rs := by
  simp only [nword,pword,sword,radius,rows,rest₁,rest₂,rest₃,Function.comp_apply,pack,
    extractPrefix_pairBits,discardPrefix_pairBits,and_self]

def twice (x : List Bool) : List Bool := nword x++nword x
noncomputable def twice_computes : PolyComputes twice := nword_computes.append nword_computes
def blocks (x : List Bool) : List Bool :=
  RepeatedAppend.copies (nword x).length (nword x)++
    RepeatedAppend.copies (twice x).length (pword x++sword x)++[true]
noncomputable def blocks_computes : PolyComputes blocks :=
  ((copy_computes nword_computes nword_computes).append
    (copy_computes twice_computes (pword_computes.append sword_computes))).append (const_computes [true])
def budgetWord (x : List Bool) : List Bool := RepeatedAppend.copies (twice x).length (blocks x)
noncomputable def budgetWord_computes : PolyComputes budgetWord := copy_computes twice_computes blocks_computes
lemma budgetWord_pack (n p s R : ℕ) (rs : List (Row n)) :
    budgetWord (pack n p s R rs)=List.replicate (iterationBudget n p s) true := by
  obtain ⟨hn,hp,hs,_,_⟩ := projections_pack n p s R rs
  simp only [budgetWord,blocks,twice,hn,hp,hs,←List.replicate_add,copies_replicate,List.length_replicate]
  change RepeatedAppend.copies (n+n) (List.replicate (n*n+(n+n)*(p+s)) true++List.replicate 1 true)=_
  rw [←List.replicate_add,copies_replicate]
  congr 1
  unfold iterationBudget iterationBlocks
  ring

noncomputable def dimBits : List Bool → List Bool := lengthBits ∘ nword
noncomputable def dimBits_computes : PolyComputes dimBits := nword_computes.comp lengthBits_computes
lemma dimBits_pack (n p s R : ℕ) (rs : List (Row n)) : dimBits (pack n p s R rs)=n.bits := by
  rw [dimBits,Function.comp_apply,lengthBits_eq,(projections_pack n p s R rs).1,List.length_replicate]
noncomputable def powerWords (x : List Bool) : List Bool := threePower (budgetWord x++[true])
noncomputable def powerWords_computes : PolyComputes powerWords :=
  (budgetWord_computes.append (const_computes [true])).comp threePower_computes
noncomputable def cubeWords (x : List Bool) : List Bool := (value (dimBits x)*value (dimBits x)*value (dimBits x)).bits
noncomputable def cubeWords_computes : PolyComputes cubeWords := by
  unfold cubeWords
  have hh := NatOps.mul (NatOps.mul dimBits_computes dimBits_computes) dimBits_computes
  simpa only [value_bits] using hh
noncomputable def gridWords (x : List Bool) : List Bool := (16*value (cubeWords x)*value (powerWords x)).bits
noncomputable def gridWords_computes : PolyComputes gridWords := by
  unfold gridWords
  have hh := NatOps.mul (NatOps.mul (const_computes (16:ℕ).bits) cubeWords_computes) powerWords_computes
  simpa only [value_bits] using hh
lemma gridWords_pack (n p s R : ℕ) (rs : List (Row n)) : gridWords (pack n p s R rs)=
    (gridDenominator n (iterationBudget n p s)).bits := by
  simp only [gridWords,cubeWords,dimBits_pack,powerWords,budgetWord_pack,threePower_eq,
    List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add,value_bits]
  congr 1
  unfold gridDenominator
  ring

def radiusSquare (x : List Bool) : List Bool := BinaryRational.encode ((value (radius x):ℚ)*(value (radius x):ℚ))
noncomputable def radiusSquare_computes : PolyComputes radiusSquare :=
  RatOps.mul (RatOps.nat radius_computes) (RatOps.nat radius_computes)
noncomputable def shapeWords (x : List Bool) : List Bool :=
  BinaryEllipsoidInitial.run (pairBits (nword x,radiusSquare x))
noncomputable def shapeWords_computes : PolyComputes shapeWords := by
  unfold shapeWords
  simpa only [Function.comp_def] using
    (nword_computes.pair radiusSquare_computes).comp BinaryEllipsoidInitial.run_computes
lemma shapeWords_pack (n p s R : ℕ) (rs : List (Row n)) : shapeWords (pack n p s R rs)=
    RationalMatrix.encode (Ellipsoid.initialState n (R:ℚ)).shape := by
  obtain ⟨hn,_,_,hR,_⟩ := projections_pack n p s R rs
  simp only [shapeWords,radiusSquare,hn,hR,value_bits]
  change BinaryEllipsoidInitial.run (BinaryEllipsoidInitial.pack n ((R:ℚ)*(R:ℚ)))=_
  rw [BinaryEllipsoidInitial.run_pack]
  simp only [Ellipsoid.initialState,pow_two]

def centerWords (x : List Bool) : List Bool := BinaryEllipsoidInitial.zeroVector (nword x)
noncomputable def centerWords_computes : PolyComputes centerWords :=
  nword_computes.comp BinaryEllipsoidInitial.zeroVector_computes
lemma centerWords_pack (n p s R : ℕ) (rs : List (Row n)) : centerWords (pack n p s R rs)=
    rowEncode (Ellipsoid.initialState n (R:ℚ)).center := by
  rw [centerWords,(projections_pack n p s R rs).1,BinaryEllipsoidInitial.zeroVector_replicate]
  rfl
noncomputable def advanceInput (x : List Bool) : List Bool :=
  pairBits (dimBits x,pairBits (gridWords x,pairBits (rows x,pairBits (shapeWords x,centerWords x))))
noncomputable def advanceInput_computes : PolyComputes advanceInput :=
  dimBits_computes.pair (gridWords_computes.pair (rows_computes.pair (shapeWords_computes.pair centerWords_computes)))
lemma advanceInput_pack (n p s R : ℕ) (rs : List (Row n)) : advanceInput (pack n p s R rs)=
    BinaryEllipsoidAdvance.pack (gridDenominator n (iterationBudget n p s)) rs (Ellipsoid.initialState n (R:ℚ)) := by
  simp only [advanceInput,dimBits_pack,gridWords_pack,(projections_pack n p s R rs).2.2.2.2,
    shapeWords_pack,centerWords_pack,BinaryEllipsoidAdvance.pack,BinaryEllipsoidAdvance.stateEncode]
noncomputable def prepared (x : List Bool) : List Bool := pairBits (budgetWord x,pairBits (radius x,advanceInput x))
noncomputable def prepared_computes : PolyComputes prepared :=
  budgetWord_computes.pair (radius_computes.pair advanceInput_computes)
lemma prepared_pack (n p s R : ℕ) (rs : List (Row n)) : prepared (pack n p s R rs)=
    BinaryEllipsoidIteration.pack n (iterationBudget n p s) R rs := by
  simp only [prepared,budgetWord_pack,(projections_pack n p s R rs).2.2.2.1,advanceInput_pack,
    BinaryEllipsoidIteration.pack]
noncomputable def iterated : List Bool → List Bool := BinaryEllipsoidIteration.run ∘ prepared
noncomputable def iterated_computes : PolyComputes iterated := prepared_computes.comp BinaryEllipsoidIteration.run_computes
lemma iterated_pack (n p s R : ℕ) (rs : List (Row n)) (hn : 2≤n) (hR : 1≤R) :
    iterated (pack n p s R rs)=BinaryEllipsoidAdvance.pack (gridDenominator n (iterationBudget n p s)) rs
      (Ellipsoid.iterate (gridDenominator n (iterationBudget n p s)) rs (Ellipsoid.initialState n (R:ℚ)) (iterationBudget n p s)) := by
  rw [iterated,Function.comp_apply,prepared_pack,BinaryEllipsoidIteration.run_pack n _ R rs hn hR]
noncomputable def result (x : List Bool) : List Bool :=
  if BinaryEllipsoidAdvance.found x=[] then true::BinaryEllipsoidAdvance.center x else []
noncomputable def result_computes : PolyComputes result := by
  have hh := (BinaryEllipsoidAdvance.found_computes.comp isEmpty_computes).cond
    (BinaryEllipsoidAdvance.center_computes.comp (prefix_computes true)) (const_computes [])
  unfold result
  simpa only [Function.comp_def,decide_eq_true_eq] using hh
noncomputable def run : List Bool → List Bool := result ∘ iterated
noncomputable def run_computes : PolyComputes run := iterated_computes.comp result_computes
lemma run_pack (n p s R : ℕ) (rs : List (Row n)) (hn : 2≤n) (hR : 1≤R) :
    run (pack n p s R rs)=WordList.Find.optionEncode ((Ellipsoid.weakSolve rs (R:ℚ) p s).map rowEncode) := by
  rw [run,Function.comp_apply,iterated_pack n p s R rs hn hR]
  simp only [result,BinaryEllipsoidAdvance.found_pack,BinaryEllipsoidAdvance.center_pack,weakSolve]
  cases he : badRow rs (Ellipsoid.iterate (gridDenominator n (iterationBudget n p s)) rs
      (Ellipsoid.initialState n (R:ℚ)) (iterationBudget n p s)).center with
  | none => simp [WordList.Find.optionEncode]
  | some r => simp [WordList.Find.optionEncode]
end BinaryWeakSolve
end MetricKMedianRecovery.BitMachine

end OAI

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
  · subst n; simp [Nat.log2_zero]
  · rw [if_neg hn]
    change RepeatedAppend.copies n.bits.length (List.replicate 1 true)=_
    rw [UnaryResources.copies_replicate,Nat.mul_one,bits_length_log n hn]
end NaturalArray
end MetricKMedianRecovery.BitMachine

end OAI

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

namespace OAI

namespace MetricKMedianRecovery.BitMachine

section
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid
namespace BinaryDecision
open WordList RationalMatrix

def boundOp (x : List Bool) : List Bool := pairBits (discardPrefix x,extractPrefix x)
noncomputable def boundOp_computes : PolyComputes boundOp := discardPrefix_computes.pair extractPrefix_computes
lemma boundOp_pair {n : ℕ} (b : ℚ) (a : Fin n → ℚ) :
    boundOp (pairBits (BinaryRational.encode b,rowEncode a))=BinaryRow.encode ⟨a,b⟩ := by
  simp only [boundOp,extractPrefix_pairBits,discardPrefix_pairBits,BinaryRow.encode]
noncomputable def boxShape (s : Bool) (x : List Bool) : List Bool :=
  BinaryEllipsoidInitial.run (pairBits (nword x,BinaryRational.encode (if s then 1 else -1)))
noncomputable def boxShape_computes (s : Bool) : PolyComputes (boxShape s) := by
  unfold boxShape
  simpa only [Function.comp_def] using
    (PolyComputes.comp
      (f:=fun input=>pairBits (nword input,BinaryRational.encode (if s then 1 else -1)))
      (g:=BinaryEllipsoidInitial.run)
      (nword_computes.pair (const_computes (BinaryRational.encode (if s then 1 else -1))))
      BinaryEllipsoidInitial.run_computes)
lemma boxShape_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) (s : Bool) :
    boxShape s (pack A b B H)=RationalMatrix.encode (fun i j=>(boundedMatrix A (.inr (s,i)) j:ℚ)) := by
  rw [boxShape,(projections_pack A b B H).1]
  change BinaryEllipsoidInitial.run (BinaryEllipsoidInitial.pack n (if s then 1 else -1))=_
  rw [BinaryEllipsoidInitial.run_pack]
  congr 1
  ext i j
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,boundedMatrix]
  by_cases hij : i=j
  · subst j; cases s <;> simp
  · have hji : j≠i := Ne.symm hij
    simp only [hij,hji,ite_false,Int.cast_zero,mul_zero]
noncomputable def boxWords (s : Bool) (x : List Bool) : List Bool :=
  mapWith boundOp (pairBits (BinaryRational.encode (value (bound x):ℚ),boxShape s x))
noncomputable def boxWords_computes (s : Bool) : PolyComputes (boxWords s) := by
  unfold boxWords
  simpa only [Function.comp_def] using
    (PolyComputes.comp
      (f:=fun input=>pairBits (BinaryRational.encode (value (bound input):ℚ),boxShape s input))
      (g:=mapWith boundOp)
      ((RatOps.nat bound_computes).pair (boxShape_computes s))
      (mapWith_computes boundOp_computes))
lemma boxWords_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) (s : Bool) :
    boxWords s (pack A b B H)=BinaryRow.rowsEncode (List.ofFn (fun i=>integerRow (boundedMatrix A (.inr (s,i))) B)) := by
  simp only [boxWords,(projections_pack A b B H).2.2.1,value_bits,boxShape_pack,RationalMatrix.encode,
    mapWith_ofFn,boundOp_pair,BinaryRow.rowsEncode,List.map_ofFn,Function.comp_def,integerRow,Int.cast_natCast]
noncomputable def boundedWords (x : List Bool) : List Bool := rows x++boxWords true x++boxWords false x
noncomputable def boundedWords_computes : PolyComputes boundedWords :=
  (rows_computes.append (boxWords_computes true)).append (boxWords_computes false)
lemma boundedWords_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    boundedWords (pack A b B H)=BinaryRow.rowsEncode (boundedRows A b B) := by
  simp only [boundedWords,(projections_pack A b B H).2.2.2.2,boxWords_pack,
    boundedRows,BinaryRow.rowsEncode,List.map_append,encode_append]

def relaxedOp (x : List Bool) : List Bool :=
  pairBits (extractPrefix (discardPrefix x),BinaryRational.encode
    (BinaryRational.decode (discardPrefix (discardPrefix x))+BinaryRational.decode (extractPrefix x)))
noncomputable def relaxedOp_computes : PolyComputes relaxedOp :=
  (discardPrefix_computes.comp extractPrefix_computes).pair
    (RatOps.add (RatOps.ofWords (discardPrefix_computes.comp discardPrefix_computes))
      (RatOps.ofWords extractPrefix_computes))
lemma relaxedOp_pair {n : ℕ} (eps : ℚ) (r : Row n) :
    relaxedOp (pairBits (BinaryRational.encode eps,BinaryRow.encode r))=BinaryRow.encode (relaxedRow eps r) := by
  simp only [relaxedOp,BinaryRow.encode,extractPrefix_pairBits,discardPrefix_pairBits,
    BinaryRational.decode_encode,relaxedRow]
noncomputable def relaxedWords (x : List Bool) : List Bool := mapWith relaxedOp (pairBits (epsilon x,boundedWords x))
noncomputable def relaxedWords_computes : PolyComputes relaxedWords := by
  unfold relaxedWords
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits (epsilon input,boundedWords input))
      (g:=mapWith relaxedOp) (epsilon_computes.pair boundedWords_computes)
      (mapWith_computes relaxedOp_computes))
lemma relaxedWords_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    relaxedWords (pack A b B H)=BinaryRow.rowsEncode (relaxedRows (gapEpsilon m n H) (boundedRows A b B)) := by
  simp only [relaxedWords,epsilon_pack,boundedWords_pack,BinaryRow.rowsEncode,mapWith_encode,
    List.map_map,Function.comp_def,relaxedOp_pair,relaxedRows]
noncomputable def prepared (x : List Bool) : List Bool :=
  pairBits (nword x,pairBits (precision x,pairBits (radiusPrecision x,pairBits (radius x,relaxedWords x))))
noncomputable def prepared_computes : PolyComputes prepared :=
  nword_computes.pair (precision_computes.pair (radiusPrecision_computes.pair (radius_computes.pair relaxedWords_computes)))
lemma prepared_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) :
    prepared (pack A b B H)=BinaryWeakSolve.pack n (precisionLog m n H) (radiusLog n B) (n*(B+1))
      (relaxedRows (gapEpsilon m n H) (boundedRows A b B)) := by
  simp only [prepared,(projections_pack A b B H).1,precision_pack,radiusPrecision_pack,radius_pack,
    relaxedWords_pack,BinaryWeakSolve.pack]
noncomputable def solved : List Bool → List Bool := BinaryWeakSolve.run ∘ prepared
noncomputable def solved_computes : PolyComputes solved := prepared_computes.comp BinaryWeakSolve.run_computes
noncomputable def run (x : List Bool) : List Bool := [!decide (solved x=[])]
noncomputable def run_computes : PolyComputes run := by
  have hh := (solved_computes.comp isEmpty_computes).cond (const_computes [false]) (const_computes [true])
  unfold run
  convert hh using 1
  funext x
  by_cases h : solved x=[] <;> simp [h]
lemma run_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) (hn : 2≤n) :
    run (pack A b B H)=[integerDecide A b B H] := by
  have hR : 1≤n*(B+1) := by nlinarith
  simp only [run,solved,Function.comp_apply,prepared_pack,BinaryWeakSolve.run_pack _ _ _ _ _ hn hR,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,integerDecide]
  cases weakSolve (relaxedRows (gapEpsilon m n H) (boundedRows A b B)) ((n:ℚ)*(B+1))
    (precisionLog m n H) (radiusLog n B) <;> simp [WordList.Find.optionEncode]
lemma run_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ)
    (hn : 2≤n) (hBH : B+1≤H) (hA : ∀ r j, |A r j|≤(H:ℤ)) (hb : ∀ r, |b r|≤(H:ℤ)) :
    run (pack A b B H)=[true] ↔
      ∃ x : Fin n → ℝ, (∀ r, (∑ j, (A r j:ℝ)*x j)≤(b r:ℝ)) ∧ (∀ j, |x j|≤(B:ℝ)) := by
  rw [run_pack A b B H hn]
  simpa only [List.cons.injEq,and_true] using integerDecide_correct A b B H hn hBH hA hb
end BinaryDecision
end
open WordOperations BinaryArithmetic
namespace NaturalArray
open WordList

def signedOp (x : List Bool) : List Bool := Signed.encode (value (discardPrefix x):ℤ)
noncomputable def signedOp_computes : PolyComputes signedOp := Signed.cast_computes discardPrefix_computes
noncomputable def sumWords (x : List Bool) : List Bool :=
  (IntegerArray.sumWords (mapWith signedOp (pairBits ([],x)))).tail
noncomputable def sumWords_computes : PolyComputes sumWords := by
  unfold sumWords
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=mapWith signedOp ∘ (fun input=>pairBits ([],input)))
      (g:=List.tail ∘ IntegerArray.sumWords)
      (PolyComputes.comp (f:=fun input=>pairBits ([],input)) (g:=mapWith signedOp)
        ((const_computes []).pair id_computes) (mapWith_computes signedOp_computes))
      (PolyComputes.comp (f:=IntegerArray.sumWords) (g:=List.tail)
        IntegerArray.sumWords_computes WordOperations.tail_computes))
lemma sumWords_encode (xs : List ℕ) : sumWords (encode xs)=xs.sum.bits := by
  simp only [sumWords,encode,mapWith_encode,List.map_map,Function.comp_def,signedOp,discardPrefix_pairBits,value_bits]
  have hh := IntegerArray.sumWords_encode (xs.map (fun n : ℕ => (n:ℤ)))
  simp only [IntegerArray.encode,List.map_map,Function.comp_def] at hh
  rw [hh]
  clear hh
  have hs : (xs.map (fun n : ℕ => (n:ℤ))).sum=(xs.sum:ℤ) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add]
  rw [hs,Signed.encode,List.tail_cons,Int.natAbs_natCast]
end NaturalArray
end MetricKMedianRecovery.BitMachine

end OAI

namespace OAI
namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility
def boundedIntegerDecide {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) : Bool :=
  integerDecide (padMatrix A) b B (dataHeight (padMatrix A) b B)

theorem boundedIntegerDecide_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) :
    boundedIntegerDecide A b B=true ↔
      ∃ x : Fin n → ℝ, (∀ r, (∑ j, (A r j:ℝ)*x j)≤(b r:ℝ)) ∧ (∀ j, |x j|≤(B:ℝ)) := by
  have hh := dataHeight_bounds (padMatrix A) b B
  exact (integerDecide_correct (padMatrix A) b B _ (by omega) hh.1 hh.2.1 hh.2.2).trans
    (pad_feasible A b B)

end MetricKMedianRecovery.Ellipsoid
end OAI
namespace OAI

namespace MetricKMedianRecovery.BitMachine

namespace BinaryBoundedDecision
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid
open WordList RationalMatrix

def pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) : List Bool :=
  pairBits (List.replicate n true,pairBits (List.replicate m true,
    pairBits (B.bits,BinaryRow.rowsEncode (List.ofFn (fun r=>integerRow (A r) (b r))))))
def nword : List Bool → List Bool := extractPrefix
def rest₁ : List Bool → List Bool := discardPrefix
def mword : List Bool → List Bool := extractPrefix ∘ rest₁
def rest₂ : List Bool → List Bool := discardPrefix ∘ rest₁
def bound : List Bool → List Bool := extractPrefix ∘ rest₂
def rows : List Bool → List Bool := discardPrefix ∘ rest₂
noncomputable def nword_computes : PolyComputes nword := extractPrefix_computes
noncomputable def rest₁_computes : PolyComputes rest₁ := discardPrefix_computes
noncomputable def mword_computes : PolyComputes mword := rest₁_computes.comp extractPrefix_computes
noncomputable def rest₂_computes : PolyComputes rest₂ := rest₁_computes.comp discardPrefix_computes
noncomputable def bound_computes : PolyComputes bound := rest₂_computes.comp extractPrefix_computes
noncomputable def rows_computes : PolyComputes rows := rest₂_computes.comp discardPrefix_computes
lemma projections_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) :
    nword (pack A b B)=List.replicate n true ∧ mword (pack A b B)=List.replicate m true ∧
    bound (pack A b B)=B.bits ∧
    rows (pack A b B)=BinaryRow.rowsEncode (List.ofFn (fun r=>integerRow (A r) (b r))) := by
  simp only [pack,nword,mword,rest₁,rest₂,bound,rows,Function.comp_apply,
    extractPrefix_pairBits,discardPrefix_pairBits,and_self]

def numAbs (x : List Bool) : List Bool := (extractPrefix x).tail
noncomputable def numAbs_computes : PolyComputes numAbs := extractPrefix_computes.comp WordOperations.tail_computes
lemma numAbs_encode (q : ℚ) : numAbs (BinaryRational.encode q)=q.num.natAbs.bits := by
  simp only [numAbs,BinaryRational.encode,extractPrefix_pairBits,Signed.encode,List.tail_cons]
def numAbsOp : List Bool → List Bool := numAbs ∘ discardPrefix
noncomputable def numAbsOp_computes : PolyComputes numAbsOp := discardPrefix_computes.comp numAbs_computes
noncomputable def coeffAbs (x : List Bool) : List Bool := mapWith numAbsOp (pairBits ([],extractPrefix x))
noncomputable def coeffAbs_computes : PolyComputes coeffAbs := by
  unfold coeffAbs
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],extractPrefix input)) (g:=mapWith numAbsOp)
      ((const_computes []).pair extractPrefix_computes) (mapWith_computes numAbsOp_computes))
lemma coeffAbs_row {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    coeffAbs (BinaryRow.encode (integerRow a b))=NaturalArray.encode (List.ofFn (fun j=>(a j).natAbs)) := by
  simp [coeffAbs,BinaryRow.encode,integerRow,extractPrefix_pairBits,rowEncode_eq,mapWith_ofFn,
    numAbsOp,numAbs_encode,NaturalArray.encode,Function.comp_def]
noncomputable def coeffSum : List Bool → List Bool := NaturalArray.sumWords ∘ coeffAbs
noncomputable def coeffSum_computes : PolyComputes coeffSum := coeffAbs_computes.comp NaturalArray.sumWords_computes
lemma coeffSum_row {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    coeffSum (BinaryRow.encode (integerRow a b))=(∑ j, (a j).natAbs).bits := by
  rw [coeffSum,Function.comp_apply,coeffAbs_row,NaturalArray.sumWords_encode,List.sum_ofFn]
noncomputable def rowHeight (x : List Bool) : List Bool :=
  (value (numAbs (discardPrefix x))+value (coeffSum x)).bits
noncomputable def rowHeight_computes : PolyComputes rowHeight :=
  NatOps.add (discardPrefix_computes.comp numAbs_computes) coeffSum_computes
lemma rowHeight_row {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    rowHeight (BinaryRow.encode (integerRow a b))=(b.natAbs+∑ j, (a j).natAbs).bits := by
  unfold rowHeight
  rw [coeffSum_row]
  simp [BinaryRow.encode,integerRow,numAbs_encode,discardPrefix_pairBits,value_bits]
noncomputable def rowHeightOp : List Bool → List Bool := rowHeight ∘ discardPrefix
noncomputable def rowHeightOp_computes : PolyComputes rowHeightOp := discardPrefix_computes.comp rowHeight_computes
noncomputable def rowHeights (x : List Bool) : List Bool := mapWith rowHeightOp (pairBits ([],rows x))
noncomputable def rowHeights_computes : PolyComputes rowHeights := by
  unfold rowHeights
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],rows input)) (g:=mapWith rowHeightOp)
      ((const_computes []).pair rows_computes) (mapWith_computes rowHeightOp_computes))
lemma rowHeights_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) :
    rowHeights (pack A b B)=NaturalArray.encode (List.ofFn (fun r=>(b r).natAbs+∑ j, (A r j).natAbs)) := by
  simp only [rowHeights,(projections_pack A b B).2.2.2,BinaryRow.rowsEncode,List.map_ofFn,
    Function.comp_def,mapWith_ofFn,rowHeightOp,discardPrefix_pairBits,rowHeight_row,NaturalArray.encode]
noncomputable def heightSum : List Bool → List Bool := NaturalArray.sumWords ∘ rowHeights
noncomputable def heightSum_computes : PolyComputes heightSum := rowHeights_computes.comp NaturalArray.sumWords_computes
noncomputable def height (x : List Bool) : List Bool := (value (bound x)+1+value (heightSum x)).bits
noncomputable def height_computes : PolyComputes height := by
  unfold height
  have hh := NatOps.add (NatOps.add bound_computes (const_computes (1:ℕ).bits)) heightSum_computes
  simpa only [value_bits] using hh
lemma height_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) :
    height (pack A b B)=(dataHeight A b B).bits := by
  simp only [height,(projections_pack A b B).2.2.1,heightSum,Function.comp_apply,rowHeights_pack,
    NaturalArray.sumWords_encode,List.sum_ofFn,value_bits,dataHeight]
lemma dataHeight_pad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) :
    dataHeight (padMatrix A) b B=dataHeight A b B := by
  simp [dataHeight,padMatrix,Fin.sum_univ_add]

def padRow (x : List Bool) : List Bool :=
  pairBits (extractPrefix x++WordList.encode [BinaryRational.encode 0,BinaryRational.encode 0],discardPrefix x)
noncomputable def padRow_computes : PolyComputes padRow :=
  (extractPrefix_computes.append (const_computes (WordList.encode [BinaryRational.encode 0,BinaryRational.encode 0]))).pair
    discardPrefix_computes
lemma padRow_row {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    padRow (BinaryRow.encode (integerRow a b))=BinaryRow.encode (integerRow (Fin.append a (fun _ : Fin 2=>0)) b) := by
  have he : (fun j : Fin (n+2) => ((Fin.append a (fun _ : Fin 2=>(0:ℤ)) j : ℤ):ℚ))=Fin.append (fun j=>(a j:ℚ)) (fun _ : Fin 2=>0) := by
    funext j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j <;> simp
  simp only [padRow,BinaryRow.encode,integerRow,extractPrefix_pairBits,discardPrefix_pairBits,he,rowEncode,
    List.ofFn_fin_append,RationalArray.encode,List.map_append,encode_append]
  rfl
noncomputable def padRowOp : List Bool → List Bool := padRow ∘ discardPrefix
noncomputable def padRowOp_computes : PolyComputes padRowOp := discardPrefix_computes.comp padRow_computes
noncomputable def paddedRows (x : List Bool) : List Bool := mapWith padRowOp (pairBits ([],rows x))
noncomputable def paddedRows_computes : PolyComputes paddedRows := by
  unfold paddedRows
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],rows input)) (g:=mapWith padRowOp)
      ((const_computes []).pair rows_computes) (mapWith_computes padRowOp_computes))
lemma paddedRows_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) :
    paddedRows (pack A b B)=BinaryRow.rowsEncode (List.ofFn (fun r=>integerRow (padMatrix A r) (b r))) := by
  simp only [paddedRows,(projections_pack A b B).2.2.2,BinaryRow.rowsEncode,List.map_ofFn,
    Function.comp_def,mapWith_ofFn,padRowOp,discardPrefix_pairBits,padRow_row,padMatrix]
noncomputable def prepared (x : List Bool) : List Bool :=
  pairBits (nword x++[true,true],pairBits (mword x,pairBits (bound x,pairBits (height x,paddedRows x))))
noncomputable def prepared_computes : PolyComputes prepared :=
  (nword_computes.append (const_computes [true,true])).pair
    (mword_computes.pair (bound_computes.pair (height_computes.pair paddedRows_computes)))
lemma prepared_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) :
    prepared (pack A b B)=BinaryDecision.pack (padMatrix A) b B (dataHeight (padMatrix A) b B) := by
  simp only [prepared,(projections_pack A b B).1,(projections_pack A b B).2.1,
    (projections_pack A b B).2.2.1,height_pack,paddedRows_pack,dataHeight_pad,BinaryDecision.pack]
  congr 2
  simpa using (List.replicate_add n 2 true).symm
noncomputable def run : List Bool → List Bool := BinaryDecision.run ∘ prepared
noncomputable def run_computes : PolyComputes run := prepared_computes.comp BinaryDecision.run_computes
lemma run_pack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) :
    run (pack A b B)=[boundedIntegerDecide A b B] := by
  rw [run,Function.comp_apply,prepared_pack,BinaryDecision.run_pack _ _ _ _ (by omega)]
  rfl
lemma run_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ) :
    run (pack A b B)=[true] ↔
      ∃ x : Fin n → ℝ, (∀ r, (∑ j, (A r j:ℝ)*x j)≤(b r:ℝ)) ∧ (∀ j, |x j|≤(B:ℝ)) := by
  rw [run_pack]
  simpa only [List.cons.injEq,and_true] using boundedIntegerDecide_correct A b B
end BinaryBoundedDecision
end MetricKMedianRecovery.BitMachine

end OAI

#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.dummy
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.dummy_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.dummy_replicate
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.indices
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.indices_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.indices_replicate
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.ctx
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.col
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.ctx_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.row_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.col_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.entryWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.entryWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.entryWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.rowInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.rowInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.rowWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.rowWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.rowWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.runInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.runInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.zeroVector
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.zeroVector_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidInitial.zeroVector_replicate
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.pack_length
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.advance_pack_length
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.coeff_length
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.input_bounds
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.shapePoly
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.vectorPoly
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.quadPoly
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.incrementPoly
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.centerPoly
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.storagePoly
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.shapePoly_eval
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.incrementPoly_eval
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.centerPoly_eval
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.storagePoly_eval
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.shape_mono
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.increment_mono
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.vector_encode_height
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.iterate_length_bound
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.boundCounter
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.prepared
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.prepared_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryEllipsoidIteration.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.nword
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.rest₁
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.rest₂
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.rest₃
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.pword
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.sword
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.radius
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.rows
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.nword_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.rest₁_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.rest₂_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.rest₃_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.pword_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.sword_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.radius_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.rows_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.projections_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.twice
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.twice_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.blocks
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.blocks_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.budgetWord
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.budgetWord_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.budgetWord_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.dimBits
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.dimBits_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.dimBits_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.powerWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.powerWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.cubeWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.cubeWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.gridWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.gridWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.gridWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.radiusSquare
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.radiusSquare_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.shapeWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.shapeWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.shapeWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.centerWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.centerWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.centerWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.advanceInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.advanceInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.advanceInput_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.prepared
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.prepared_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.prepared_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.iterated
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.iterated_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.iterated_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.result
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.result_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryWeakSolve.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.product_le
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.product_length
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.mulOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.mulOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.fold_mul
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.productWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.productWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.productWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.exponentiate
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.exponentiate_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.exponentiate_pair
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.nextOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.nextOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.factorialWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.factorialWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.factorial_list
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.factorialWords_replicate
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.bits_length_log
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.unaryLog
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.unaryLog_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.unaryLog_bits
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.nword
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rest₁
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.mword
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rest₂
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.bound
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rest₃
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.height
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rows
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.nword_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rest₁_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.mword_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rest₂_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.bound_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rest₃_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.height_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rows_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.projections_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.dim
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.count
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.dim_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.count_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.dim_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.count_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.nextDim
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.nextDim_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.nextDim_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rowFactor
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.rowFactor_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.base
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.base_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.power
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.power_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.factorial
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.factorial_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.gap
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.gap_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.gap_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.doubledGap
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.doubledGap_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.epsilon
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.epsilon_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.epsilon_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.precisionArg
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.precisionArg_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.precision
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.precision_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.precision_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.radius
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.radius_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.radius_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.radiusPrecision
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.radiusPrecision_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.radiusPrecision_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boundOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boundOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boundOp_pair
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boxShape
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boxShape_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boxShape_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boxWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boxWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boxWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boundedWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boundedWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.boundedWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.relaxedOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.relaxedOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.relaxedOp_pair
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.relaxedWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.relaxedWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.relaxedWords_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.prepared
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.prepared_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.prepared_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.solved
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.solved_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryDecision.run_correct
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.signedOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.signedOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.sumWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.sumWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.NaturalArray.sumWords_encode
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.boundedIntegerDecide
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.boundedIntegerDecide_correct
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.nword
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rest₁
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.mword
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rest₂
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.bound
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rows
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.nword_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rest₁_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.mword_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rest₂_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.bound_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rows_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.projections_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.numAbs
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.numAbs_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.numAbs_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.numAbsOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.numAbsOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.coeffAbs
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.coeffAbs_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.coeffAbs_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.coeffSum
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.coeffSum_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.coeffSum_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rowHeight
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rowHeight_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rowHeight_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rowHeightOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rowHeightOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rowHeights
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rowHeights_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.rowHeights_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.heightSum
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.heightSum_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.height
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.height_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.height_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.dataHeight_pad
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.padRow
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.padRow_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.padRow_row
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.padRowOp
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.padRowOp_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.paddedRows
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.paddedRows_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.paddedRows_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.prepared
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.prepared_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.prepared_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.run_pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryBoundedDecision.run_correct
