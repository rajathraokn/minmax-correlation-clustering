import Polylog.BitDecide

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Modules regrouped and
imports narrowed for Lean 4.37. Selection based on the previous
Astra upper bound with the local arithmetic and matrix encodings. -/

-- Source Recovery/BoundedDecision.lean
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
