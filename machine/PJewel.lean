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
import PGem
namespace OAI
namespace MetricKMedianRecovery.BitMachine
open WordOperations
namespace WordList
noncomputable def crossWith (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  flatMapWith (fun w=>mapWith f (pairBits (discardPrefix w,extractPrefix w)))
    (pairBits (discardPrefix x,extractPrefix x))
noncomputable def crossWith_computes {f : List Bool → List Bool} (hf : PolyComputes f) : PolyComputes (crossWith f) := by
  have mapComputes : PolyComputes
      (fun input=>mapWith f (pairBits (discardPrefix input,extractPrefix input))) := by
    simpa only [Function.comp_def] using
      (PolyComputes.comp (f:=fun input=>pairBits (discardPrefix input,extractPrefix input))
        (g:=mapWith f) (discardPrefix_computes.pair extractPrefix_computes) (mapWith_computes hf))
  unfold crossWith
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits (discardPrefix input,extractPrefix input))
      (g:=flatMapWith (fun input=>mapWith f (pairBits (discardPrefix input,extractPrefix input))))
      (discardPrefix_computes.pair extractPrefix_computes) (flatMapWith_computes mapComputes))
lemma crossWith_encode (f : List Bool → List Bool) (xs ys : List (List Bool)) :
    crossWith f (pairBits (encode xs,encode ys))=
      encode (xs.flatMap (fun x=>ys.map (fun y=>f (pairBits (x,y))))) := by
  unfold crossWith
  simp only [extractPrefix_pairBits,discardPrefix_pairBits]
  apply flatMapWith_encode
  intro w _
  simp only [extractPrefix_pairBits,discardPrefix_pairBits,mapWith_encode]
noncomputable def cross : List Bool → List Bool := crossWith id
noncomputable def cross_computes : PolyComputes cross := crossWith_computes id_computes
lemma cross_encode (xs ys : List (List Bool)) :
    cross (pairBits (encode xs,encode ys))=encode (xs.flatMap (fun x=>ys.map (fun y=>pairBits (x,y)))) :=
  crossWith_encode id xs ys
end WordList
end MetricKMedianRecovery.BitMachine
end OAI

namespace CorrelationClustering.Astra.UnitBox
open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic

def padCell (x : List Bool) := if decide (x = []) then BinaryRational.encode 0 else x

noncomputable def padProgram : PolyComputes padCell :=
  isEmpty_computes.cond (const_computes (BinaryRational.encode 0)) id_computes

theorem pad_cell (q : ℚ) : padCell (BinaryRational.encode q) = BinaryRational.encode q := by
  have ne : BinaryRational.encode q ≠ [] := by
    intro h
    have e := BinaryRational.encode_length q
    rw [h,List.length_nil] at e
    omega
  simp [padCell,ne]

noncomputable def readCell (x : List Bool) :=
  padCell (WordList.Lookup.run (pairBits (discardPrefix x,extractPrefix x)))

noncomputable def readProgram : PolyComputes readCell :=
  ((discardPrefix_computes.pair extractPrefix_computes).comp WordList.Lookup.run_computes).comp
    padProgram

noncomputable def readCells (x : List Bool) := WordList.mapWith readCell x

noncomputable def cellsProgram : PolyComputes readCells :=
  WordList.mapWith_computes readProgram

theorem lookup_rat (xs : List ℚ) (j : ℕ) :
    readCell (pairBits (RationalArray.encode xs,j.bits)) =
      BinaryRational.encode (xs[j]?.getD 0) := by
  rw [readCell,discardPrefix_pairBits,extractPrefix_pairBits,RationalArray.encode,
    WordList.Lookup.run_encode,List.getElem?_map]
  cases xs[j]? with
  | none => rfl
  | some q => exact pad_cell q

theorem lookup_row (xs : List ℚ) (js : List ℕ) :
    readCells (pairBits (wireRow xs,slotWords js)) =
      wireRow (js.map (fun j => xs[j]?.getD 0)) := by
  rw [← gem_wire_row,← gem_wire_row]
  simp only [readCells,slotWords,WordList.mapWith_encode,List.map_map,Function.comp_def,lookup_rat]
  simp only [RationalArray.encode,List.map_map,Function.comp_def]

/-- Supply the two formatting constants before all LP coordinates. -/
def gatherData (x : List Bool) :=
  let row := (discardPrefix (extractPrefix (discardPrefix x))).tail
  WordList.cons (BinaryRational.encode 0) (WordList.cons (BinaryRational.encode 1) row)

noncomputable def gatherRun (x : List Bool) :=
  readCells (pairBits (gatherData x,extractPrefix x)) ++ false::discardPrefix (discardPrefix x)

noncomputable def gatherDataProgram : PolyComputes gatherData := by
  have row := ((discardPrefix_computes.comp extractPrefix_computes).comp
    discardPrefix_computes).comp WordOperations.tail_computes
  have data := WordList.cons_computes (const_computes (BinaryRational.encode 0))
    (WordList.cons_computes (const_computes (BinaryRational.encode 1)) row)
  unfold gatherData
  simpa only [Function.comp_def] using data

noncomputable def gatherProgram : PolyComputes gatherRun := by
  have tail := (discardPrefix_computes.comp discardPrefix_computes).comp
    (WordOperations.prefix_computes false)
  have prog := ((gatherDataProgram.pair extractPrefix_computes).comp cellsProgram).append tail
  unfold gatherRun
  simpa only [Function.comp_def] using prog

theorem gather_run {d : ℕ} (x : Fin d → ℚ) (B : ℕ) (js : List ℕ) (t : List Bool) :
    gatherRun (pairBits (slotWords js,wirePair (pointWord B x) t)) =
      wireRow (js.map (fun j => ((0:ℚ)::1::List.ofFn x)[j]?.getD 0)) ++ false::t := by
  change gatherRun (pairBits (slotWords js,
    pairBits (pairBits (B.bits,true::wireRow (List.ofFn x)),t))) = _
  simp only [gatherRun,gatherData,discardPrefix_pairBits,extractPrefix_pairBits,List.tail_cons]
  exact congrArg (fun r => r ++ false::t) (lookup_row (0::1::List.ofFn x) js)

def rootIndex (w : List Bool) :=
  (rootSlot (value (extractPrefix w)) (value (extractPrefix (discardPrefix w)))
    (value (discardPrefix (discardPrefix w)))).bits

noncomputable def rootIndexProgram : PolyComputes rootIndex := by
  have n := extractPrefix_computes
  have d := discardPrefix_computes
  have y := d.comp n
  have x := d.comp d
  have a := NatOps.mul n n
  have b := NatOps.mul y (NatOps.mul n a)
  have c := NatOps.add (NatOps.mul x a) (NatOps.add (NatOps.mul y n) x)
  have z := NatOps.add (NatOps.add b c) (const_computes (2 : ℕ).bits)
  unfold rootIndex
  simpa only [rootSlot,Function.comp_def,value_bits] using z

noncomputable def rootSlots (xs : List Bool) :=
  let ids := WordList.Indices.run xs
  WordList.mapWith rootIndex (pairBits (WordList.lengthBits xs,WordList.cross (pairBits (ids,ids))))

noncomputable def rootSlotsProgram : PolyComputes rootSlots := by
  have ids := WordList.Indices.run_computes
  have pairs := (ids.pair ids).comp WordList.cross_computes
  have h := (WordList.lengthBits_computes.pair pairs).comp (WordList.mapWith_computes rootIndexProgram)
  unfold rootSlots
  simpa only [Function.comp_def] using h

theorem root_slots (ws : List (List Bool)) :
    rootSlots (WordList.encode ws) = slotWords (rootPlan ws.length) := by
  simp only [rootSlots,WordList.Indices.run_encode,WordList.lengthBits_encode,
    WordList.cross_encode,WordList.mapWith_encode,rootPlan,slotWords,List.map_flatMap,
    List.flatMap_map,List.map_map,Function.comp_def,rootIndex,extractPrefix_pairBits,
    discardPrefix_pairBits,value_bits]

noncomputable def rootFinish (x : List Bool) :=
  let w := discardPrefix x
  let p := extractPrefix w
  if decide (p = []) then w else pairBits (p,gatherRun x)

noncomputable def rootFinishProgram : PolyComputes rootFinish := by
  have a := discardPrefix_computes
  have p := a.comp extractPrefix_computes
  have f := (p.comp isEmpty_computes).cond a (p.pair gatherProgram)
  unfold rootFinish
  simpa only [Function.comp_def] using f

noncomputable def gemRoot (f : List Bool → List Bool) (x : List Bool) :=
  rootFinish (pairBits (rootSlots (discardPrefix (extractPrefix x).tail),gemRun f x))

noncomputable def gemRootProgram {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (gemRoot f) := by
  have k := (extractPrefix_computes.comp WordOperations.tail_computes).comp discardPrefix_computes
  have h := ((k.comp rootSlotsProgram).pair (gemProgram hf)).comp rootFinishProgram
  unfold gemRoot
  simpa only [Function.comp_def] using h

theorem gem_root {f : List Bool → List Bool} (ok : GramSolver f)
    (ks : List KeyInput) (t : List Bool) : RootResult ks t (gemRoot f (wireInput (ks,t))) := by
  have e : discardPrefix (extractPrefix (wireInput (ks,t))).tail =
      WordList.encode (ks.tail.map keyBody) := by
    rw [wireInput,extractPrefix_pairBits]
    cases ks with
    | nil => rfl
    | cons k ks =>
      change discardPrefix (pairBits (keyBody k,WordList.encode (ks.map keyBody))) = _
      exact discardPrefix_pairBits _ _
  have h := gem_wire ok ks t
  refine ⟨_,h,?_⟩
  rw [gemRoot,e,root_slots,List.length_map,List.length_tail,rootFinish,discardPrefix_pairBits]
  cases sel : selectJob (numberJobs ks) with
  | none =>
    rw [WireResult,sel] at h
    rw [h]
    rfl
  | some a =>
    rw [WireResult,sel] at h
    obtain ⟨x,hx,_⟩ := h
    rw [hx,gather_run,root_wire]
    change (if decide (extractPrefix (pairBits (pointWord a.1 x,t)) = []) then _ else
      pairBits (extractPrefix (pairBits (pointWord a.1 x,t)), _)) = _
    have ne : pointWord a.1 x ≠ [] := by
      intro he
      have hh := wire_point a.1 x
      rw [he] at hh
      contradiction
    simp only [extractPrefix_pairBits,decide_eq_true_eq,ne,ite_false]
    rfl

end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

theorem gem_slate {f : Tape → Tape} (ok : GramSolver f) : SlateSolver (gemRoot f) := by
  intro n G r _ _
  exact gem_root ok _ _

noncomputable def gemFront {f : Tape → Tape} (hf : PolyComputes f) (r : ℕ) :=
  Composition.program (slateMachine r) (gemRootProgram hf).program

noncomputable def gemTime {f : Tape → Tape} (hf : PolyComputes f) :=
  (gemRootProgram hf).time.comp slateBound + slateCost

theorem gem_pipeline {f : Tape → Tape} (hf : PolyComputes f) (ok : GramSolver f)
    {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    let T := (gemTime hf + relayTime) + (handoffPrefixTime + clockTime)
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∃ t ≤ ((clockStages r+3)*T.eval 678) * n^(800360*⌈1/δ⌉₊*(14*T.natDegree)),
      Nonempty (Turing.TM2OutputsInTime (Composition.program (gemFront hf r) (relayMachine r)).machine
        (flareInput G) (some (twigIds (barkVec (vectorLabels a.1)))) t)) :=
  relay_pipeline (gemFront hf) (gemTime hf) flareInput
    (fun H r hn hr => slate_front (gemRootProgram hf) (gem_slate ok) H r hn hr) G ε he q

end CorrelationClustering.Astra.Exec.Bits.Radial.Device

#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.crossWith
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.crossWith_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.crossWith_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.cross
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.cross_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.cross_encode
#print axioms CorrelationClustering.Astra.UnitBox.padCell
#print axioms CorrelationClustering.Astra.UnitBox.padProgram
#print axioms CorrelationClustering.Astra.UnitBox.pad_cell
#print axioms CorrelationClustering.Astra.UnitBox.readCell
#print axioms CorrelationClustering.Astra.UnitBox.readProgram
#print axioms CorrelationClustering.Astra.UnitBox.readCells
#print axioms CorrelationClustering.Astra.UnitBox.cellsProgram
#print axioms CorrelationClustering.Astra.UnitBox.lookup_rat
#print axioms CorrelationClustering.Astra.UnitBox.lookup_row
#print axioms CorrelationClustering.Astra.UnitBox.gatherData
#print axioms CorrelationClustering.Astra.UnitBox.gatherRun
#print axioms CorrelationClustering.Astra.UnitBox.gatherDataProgram
#print axioms CorrelationClustering.Astra.UnitBox.gatherProgram
#print axioms CorrelationClustering.Astra.UnitBox.gather_run
#print axioms CorrelationClustering.Astra.UnitBox.rootIndex
#print axioms CorrelationClustering.Astra.UnitBox.rootIndexProgram
#print axioms CorrelationClustering.Astra.UnitBox.rootSlots
#print axioms CorrelationClustering.Astra.UnitBox.rootSlotsProgram
#print axioms CorrelationClustering.Astra.UnitBox.root_slots
#print axioms CorrelationClustering.Astra.UnitBox.rootFinish
#print axioms CorrelationClustering.Astra.UnitBox.rootFinishProgram
#print axioms CorrelationClustering.Astra.UnitBox.gemRoot
#print axioms CorrelationClustering.Astra.UnitBox.gemRootProgram
#print axioms CorrelationClustering.Astra.UnitBox.gem_root
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.gem_slate
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.gemFront
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.gemTime
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.gem_pipeline
