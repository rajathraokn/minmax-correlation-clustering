import Polylog.BitCut

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Modules regrouped and
imports narrowed for Lean 4.37. Selection based on the previous
Astra upper bound with the local arithmetic and matrix encodings. -/

-- Source Encoding/OptionEncode.lean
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
