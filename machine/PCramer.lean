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
import PJewel
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic
namespace WordList.Set

def pack (xs j v : List Bool) : List Bool := pairBits (xs,pairBits (j,v))
def target (x : List Bool) : List Bool := extractPrefix (discardPrefix (extractPrefix x))
def replacement (x : List Bool) : List Bool := discardPrefix (discardPrefix (extractPrefix x))
def oldInput (x : List Bool) : List Bool := pairBits (discardPrefix x,extractPrefix (extractPrefix x))
def oldValue (x : List Bool) : List Bool := Lookup.run (oldInput x)
noncomputable def target_computes : PolyComputes target :=
  (extractPrefix_computes.comp discardPrefix_computes).comp extractPrefix_computes
noncomputable def replacement_computes : PolyComputes replacement :=
  (extractPrefix_computes.comp discardPrefix_computes).comp discardPrefix_computes
noncomputable def oldInput_computes : PolyComputes oldInput :=
  discardPrefix_computes.pair (extractPrefix_computes.comp extractPrefix_computes)
noncomputable def oldValue_computes : PolyComputes oldValue := oldInput_computes.comp Lookup.run_computes

def op (x : List Bool) : List Bool :=
  if value (discardPrefix x)≤value (target x) then
    if value (target x)≤value (discardPrefix x) then replacement x else oldValue x
  else oldValue x
noncomputable def op_computes : PolyComputes op := by
  have hl := NatOps.le discardPrefix_computes target_computes
  have hr := NatOps.le target_computes discardPrefix_computes
  have hh := hl.cond (hr.cond replacement_computes oldValue_computes) oldValue_computes
  unfold op
  simpa only [decide_eq_true_eq] using hh
lemma op_ofFn {n : ℕ} (w : Fin n → List Bool) (i j : Fin n) (v : List Bool) :
    op (pairBits (pack (encode (List.ofFn w)) j.val.bits v,i.val.bits))=
      (if i=j then v else w i) := by
  simp only [op,pack,target,replacement,oldValue,oldInput,extractPrefix_pairBits,
    discardPrefix_pairBits,value_bits,lookup_ofFn]
  split_ifs <;> try rfl
  all_goals omega

noncomputable def input (x : List Bool) : List Bool := pairBits (x,Indices.run (extractPrefix x))
noncomputable def input_computes : PolyComputes input :=
  id_computes.pair (extractPrefix_computes.comp Indices.run_computes)
noncomputable def run (x : List Bool) : List Bool := mapWith op (input x)
noncomputable def run_computes : PolyComputes run := by
  unfold run
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=input) (g:=mapWith op) input_computes (mapWith_computes op_computes))
lemma run_ofFn {n : ℕ} (w : Fin n → List Bool) (j : Fin n) (v : List Bool) :
    run (pack (encode (List.ofFn w)) j.val.bits v)=
      encode (List.ofFn (fun i=>if i=j then v else w i)) := by
  simp only [run,input,pack,extractPrefix_pairBits,indices_ofFn,mapWith_ofFn]
  have hh (i : Fin n) := op_ofFn w i j v
  simp only [pack] at hh
  simp only [hh]
end WordList.Set
open WordOperations BinaryArithmetic
open scoped Matrix
namespace RationalMatrix
open WordList
lemma columnOp_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    columnOp (pairBits (encode A,j.val.bits))=rowEncode (fun i=>A i j) := by
  simp only [columnOp,Function.comp_apply,swapWords,discardPrefix_pairBits,extractPrefix_pairBits,encode,mapWith_ofFn,rowEncode_eq,
    lookup_ofFn]
noncomputable def matrixIndices (x : List Bool) : List Bool := pairBits (x,Indices.run x)
noncomputable def matrixIndices_computes : PolyComputes matrixIndices := id_computes.pair Indices.run_computes
noncomputable def transposeWords : List Bool → List Bool := (mapWith columnOp) ∘ matrixIndices
noncomputable def transposeWords_computes : PolyComputes transposeWords :=
  PolyComputes.comp (f:=matrixIndices) (g:=mapWith columnOp) matrixIndices_computes transposeMap_computes
lemma transposeWords_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    transposeWords (encode A)=encode A.transpose := by
  simp only [transposeWords,Function.comp_apply,matrixIndices]
  have hi := indices_ofFn (fun i=>rowEncode (A i))
  change Indices.run (encode A)=_ at hi
  rw [hi,mapWith_ofFn]
  simp only [columnOp_encode]
  rfl
noncomputable def updateInput (x : List Bool) : List Bool :=
  Set.pack (transposeWords (extractPrefix x)) (extractPrefix (discardPrefix x))
    (discardPrefix (discardPrefix x))
noncomputable def updateInput_computes : PolyComputes updateInput := by
  unfold updateInput Set.pack
  simpa only [Function.comp_def] using
    ((PolyComputes.comp (f:=extractPrefix) (g:=transposeWords)
      extractPrefix_computes transposeWords_computes).pair
    ((discardPrefix_computes.comp extractPrefix_computes).pair
      (discardPrefix_computes.comp discardPrefix_computes)))
noncomputable def updateColWords (x : List Bool) : List Bool :=
  transposeWords (Set.run (updateInput x))
noncomputable def updateColWords_computes : PolyComputes updateColWords := by
  unfold updateColWords
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=Set.run ∘ updateInput) (g:=transposeWords)
      (PolyComputes.comp (f:=updateInput) (g:=Set.run) updateInput_computes Set.run_computes)
      transposeWords_computes)
lemma updateColWords_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) (j : Fin n) :
    updateColWords (Set.pack (encode A) j.val.bits (rowEncode b))=encode (A.updateCol j b) := by
  have he : WordList.encode (List.ofFn (fun i=>if i=j then rowEncode b else rowEncode (A.transpose i)))=
      encode (A.updateCol j b).transpose := by
    rw [encode]
    congr 1
    apply congrArg List.ofFn
    funext i
    by_cases hi : i=j
    · subst i
      rw [if_pos rfl]
      apply congrArg rowEncode
      funext k
      simp only [Matrix.transpose_apply,Matrix.updateCol_self]
    · rw [if_neg hi]
      apply congrArg rowEncode
      funext k
      simp only [Matrix.transpose_apply,Matrix.updateCol_ne hi]
  unfold updateColWords updateInput
  simp only [Set.pack,extractPrefix_pairBits,discardPrefix_pairBits,transposeWords_encode]
  rw [encode,←Set.pack,Set.run_ofFn,he,transposeWords_encode,Matrix.transpose_transpose]

def cramerOpInput (x : List Bool) : List Bool :=
  Set.pack (extractPrefix (extractPrefix x)) (discardPrefix x) (discardPrefix (extractPrefix x))
noncomputable def cramerOpInput_computes : PolyComputes cramerOpInput :=
  (extractPrefix_computes.comp extractPrefix_computes).pair
    (discardPrefix_computes.pair (extractPrefix_computes.comp discardPrefix_computes))
noncomputable def cramerInput (x : List Bool) : List Bool := pairBits (x,Indices.run (extractPrefix x))
noncomputable def cramerInput_computes : PolyComputes cramerInput :=
  id_computes.pair (extractPrefix_computes.comp Indices.run_computes)
end RationalMatrix
end MetricKMedianRecovery.BitMachine

end OAI
namespace CorrelationClustering.Astra.UnitBox

open OAI.MetricKMedianRecovery
open BitMachine WordOperations WordList RationalMatrix
open scoped Matrix

def DetSolver (f : List Bool → List Bool) :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ),
    f (RationalMatrix.encode A) = BinaryRational.encode A.det

noncomputable def jewelColumn (f : List Bool → List Bool) (x : List Bool) :=
  f (updateColWords (cramerOpInput x))

noncomputable def jewelPoint (f : List Bool → List Bool) (x : List Bool) :=
  vectorScale (pairBits (BinaryRational.invWords (f (extractPrefix x)),
    mapWith (jewelColumn f) (cramerInput x)))

noncomputable def jewelProgram {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (jewelPoint f) := by
  have col : PolyComputes (jewelColumn f) :=
    by simpa only [jewelColumn,Function.comp_def] using
        (cramerOpInput_computes.comp updateColWords_computes).comp hf
  have inv := (extractPrefix_computes.comp hf).comp BinaryRational.invWords_computes
  have h := (inv.pair (cramerInput_computes.comp (mapWith_computes col))).comp vectorScale_computes
  simpa only [jewelPoint,Function.comp_def] using h

theorem jewel_column {f : List Bool → List Bool} (ok : DetSolver f)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) (j : Fin n) :
    jewelColumn f (pairBits (pairBits (RationalMatrix.encode A,rowEncode b),j.val.bits)) =
      BinaryRational.encode ((A.updateCol j b).det) := by
  simp only [jewelColumn,cramerOpInput,extractPrefix_pairBits,discardPrefix_pairBits,
    updateColWords_encode,ok _]

theorem jewel_gram {f : List Bool → List Bool} (ok : DetSolver f) : GramSolver (jewelPoint f) := by
  intro n A x unit
  have hi := indices_ofFn (fun i => rowEncode (A i))
  change Indices.run (RationalMatrix.encode A) = _ at hi
  have h : mapWith (jewelColumn f)
      (cramerInput (pairBits (RationalMatrix.encode A,rowEncode (A *ᵥ x)))) =
      rowEncode (A.cramer (A *ᵥ x)) := by
    simp only [cramerInput,extractPrefix_pairBits,hi,mapWith_ofFn,jewel_column ok]
    simp only [rowEncode_eq,Matrix.cramer_apply]
  rw [jewelPoint,h,extractPrefix_pairBits,ok,BinaryRational.invWords_encode,vectorScale_encode]
  apply congrArg rowEncode
  apply Matrix.mulVec_injective_of_isUnit unit
  rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,
    inv_mul_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero,one_smul]

end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

theorem jewel_pipeline {f : Tape → Tape} (hf : PolyComputes f) (ok : DetSolver f)
    {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let T := (gemTime (jewelProgram hf) + relayTime) + (handoffPrefixTime + clockTime)
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∃ t ≤ ((clockStages r+3)*T.eval 678) * n^(800360*⌈1/δ⌉₊*(14*T.natDegree)),
      Nonempty (Turing.TM2OutputsInTime (Composition.program (gemFront (jewelProgram hf) r) (relayMachine r)).machine
        (flareInput G) (some (twigIds (barkVec (vectorLabels a.1)))) t)) :=
  gem_pipeline (jewelProgram hf) (jewel_gram ok) G ε he q

end CorrelationClustering.Astra.Exec.Bits.Radial.Device

#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.pack
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.target
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.replacement
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.oldInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.oldValue
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.target_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.replacement_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.oldInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.oldValue_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.op
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.op_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.op_ofFn
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.input
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.input_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.run
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.run_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.Set.run_ofFn
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.columnOp_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixIndices
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.matrixIndices_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.transposeWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.transposeWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.transposeWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.updateInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.updateInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.updateColWords
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.updateColWords_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.updateColWords_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.cramerOpInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.cramerOpInput_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.cramerInput
#print axioms OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.cramerInput_computes
#print axioms CorrelationClustering.Astra.UnitBox.DetSolver
#print axioms CorrelationClustering.Astra.UnitBox.jewelColumn
#print axioms CorrelationClustering.Astra.UnitBox.jewelPoint
#print axioms CorrelationClustering.Astra.UnitBox.jewelProgram
#print axioms CorrelationClustering.Astra.UnitBox.jewel_column
#print axioms CorrelationClustering.Astra.UnitBox.jewel_gram
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.jewel_pipeline
