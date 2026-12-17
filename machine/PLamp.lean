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
import PGlow
import CorrelationClustering.AstraBoxLumen
namespace OAI
namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility PolytopeCertificate
open scoped BigOperators

def reverseRow {n : ℕ} (q : Row n) : Row n := ⟨fun j => -q.coeff j,-q.bound⟩
end MetricKMedianRecovery.Ellipsoid
end OAI
namespace OAI.MetricKMedianRecovery.BitMachine
open WordOperations
namespace WordList
noncomputable def map (f : List Bool → List Bool) (x : List Bool) : List Bool :=
  mapWith (f ∘ discardPrefix) (pairBits ([],x))
noncomputable def map_computes {f : List Bool → List Bool} (hf : PolyComputes f) : PolyComputes (map f) := by
  unfold map
  simpa only [Function.comp_def] using
    (PolyComputes.comp (f:=fun input=>pairBits ([],input)) (g:=mapWith (f ∘ discardPrefix))
      ((const_computes []).pair id_computes)
      (mapWith_computes (discardPrefix_computes.comp hf)))
lemma map_encode (f : List Bool → List Bool) (ws : List (List Bool)) :
    map f (encode ws)=encode (ws.map f) := by
  simp only [map,mapWith_encode,Function.comp_apply,discardPrefix_pairBits]
end WordList
end OAI.MetricKMedianRecovery.BitMachine
namespace OAI

namespace MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid
namespace BinaryFace
open WordList
noncomputable def negEntry : List Bool → List Bool := BinaryRational.negWords ∘ discardPrefix
noncomputable def negEntry_computes : PolyComputes negEntry := discardPrefix_computes.comp BinaryRational.negWords_computes
noncomputable def reverse (x : List Bool) : List Bool :=
  pairBits (mapWith negEntry (pairBits ([],extractPrefix x)),BinaryRational.negWords (discardPrefix x))
noncomputable def reverse_computes : PolyComputes reverse := by
  unfold reverse
  simpa only [Function.comp_def] using
    (PolyComputes.pair (f:=mapWith negEntry ∘ (fun input=>pairBits ([],extractPrefix input)))
      (g:=BinaryRational.negWords ∘ discardPrefix)
      (PolyComputes.comp (f:=fun input=>pairBits ([],extractPrefix input)) (g:=mapWith negEntry)
        ((const_computes []).pair extractPrefix_computes) (mapWith_computes negEntry_computes))
      (discardPrefix_computes.comp BinaryRational.negWords_computes))
lemma reverse_encode {n : ℕ} (q : Row n) : reverse (BinaryRow.encode q)=BinaryRow.encode (reverseRow q) := by
  simp only [reverse,BinaryRow.encode,extractPrefix_pairBits,discardPrefix_pairBits,
    RationalMatrix.rowEncode_eq,mapWith_ofFn,negEntry,Function.comp_apply,
    BinaryRational.negWords_encode,reverseRow]
end BinaryFace
end MetricKMedianRecovery.BitMachine
end OAI

namespace CorrelationClustering.Astra.UnitBox
open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic RationalLinearFeasibility Ellipsoid

theorem lumen_key {n : ℕ} (r : KeyRow n) :
    keyWord r = pairBits (r.1.bits,BinaryRow.encode (integerRow r.2.1 r.2.2)) := rfl

noncomputable def keyTest (x : List Bool) :=
  let index := discardPrefix x
  let data := extractPrefix (extractPrefix x)
  let key := discardPrefix (extractPrefix x)
  let row := WordList.Lookup.run (pairBits (index,data))
  BinaryPhaseFirst.natEq (pairBits (extractPrefix row,key))

noncomputable def keyTestProgram : PolyComputes (fun x => [keyTest x]) := by
  have data := extractPrefix_computes.comp extractPrefix_computes
  have key := extractPrefix_computes.comp discardPrefix_computes
  have row := (discardPrefix_computes.pair data).comp WordList.Lookup.run_computes
  exact ((row.comp extractPrefix_computes).pair key).comp BinaryPhaseFirst.natEq_computes

theorem key_test {n : ℕ} (xs : List (KeyRow n)) (k j : ℕ) (hj : j < xs.length) :
    keyTest (pairBits (pairBits (keyList xs,k.bits),j.bits)) =
      decide ((xs[j]?).map Prod.fst = some k) := by
  simp only [keyTest,keyList,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.Lookup.run_encode,List.getElem?_map,List.getElem?_eq_getElem hj,
    Option.map_some,Option.getD_some,keyWord,BinaryPhaseFirst.natEq,
    BinaryArithmetic.value_bits,Option.some.injEq]

noncomputable def findSlots (x : List Bool) :=
  WordList.filterWith keyTest (pairBits (x,WordList.Indices.run (extractPrefix x)))

noncomputable def findSlotsProgram : PolyComputes findSlots :=
  (id_computes.pair (extractPrefix_computes.comp WordList.Indices.run_computes)).comp
    (WordList.filterWith_computes keyTestProgram)

set_option maxHeartbeats 800000 in
theorem find_slots {n : ℕ} (xs : List (KeyRow n)) (k : ℕ) :
    findSlots (pairBits (keyList xs,k.bits)) = slotWords (keySlots xs k) := by
  rw [findSlots,extractPrefix_pairBits]
  have e : WordList.Indices.run (keyList xs) =
      WordList.encode ((List.range xs.length).map Nat.bits) := by
    rw [keyList,WordList.Indices.run_encode,List.length_map]
  rw [e,WordList.filterWith_encode,List.filter_map,slotWords,keySlots]
  simp only [Function.comp_def]
  refine congrArg WordList.encode (congrArg (List.map Nat.bits) ?_)
  apply List.filter_congr
  intro j hj
  exact key_test xs k j (List.mem_range.mp hj)

def expandedWord {n : ℕ} (r : IndexedRow n) :=
  let row := integerRow r.2.1 r.2.2
  WordList.Fold.pack (slotWords r.1) (BinaryRow.encode (reverseRow row)) (BinaryRow.encode row)

noncomputable def fillSigns (positions row : List Bool → List Bool) (x : List Bool) :=
  WordList.Fold.pack (positions x) (BinaryFace.reverse (row x)) (row x)

noncomputable def fillSignsProgram {f g : List Bool → List Bool}
    (hf : PolyComputes f) (hg : PolyComputes g) : PolyComputes (fillSigns f g) := by
  have rev := hg.comp BinaryFace.reverse_computes
  have both := WordList.Fold.pack_computes hf rev hg
  exact both

noncomputable def fixedRow := fillSigns (fun _ => []) discardPrefix
noncomputable def switchRow := fillSigns
  (fun x => findSlots (pairBits (extractPrefix x,extractPrefix (discardPrefix x))))
  (fun x => discardPrefix (discardPrefix x))

noncomputable def switchRowProgram : PolyComputes switchRow := by
  have prog := fillSignsProgram ((extractPrefix_computes.pair
    (discardPrefix_computes.comp extractPrefix_computes)).comp findSlotsProgram)
    (discardPrefix_computes.comp discardPrefix_computes)
  exact prog

noncomputable def expandRows (x : List Bool) :=
  WordList.map fixedRow x ++ WordList.mapWith switchRow (pairBits (x,x))

noncomputable def expandRowsProgram : PolyComputes expandRows := by
  have fixed := WordList.map_computes (fillSignsProgram (const_computes []) discardPrefix_computes)
  have both := (id_computes.pair id_computes).comp (WordList.mapWith_computes switchRowProgram)
  have prog := fixed.append both
  unfold expandRows fixedRow
  simpa only [Function.comp_def,id_eq] using prog

theorem expand_rows {n : ℕ} (xs : List (KeyRow n)) :
    expandRows (keyList xs) = WordList.encode ((keyExpansion xs).map expandedWord) := by
  have fixed (r : KeyRow n) : fixedRow (keyWord r) = expandedWord ([],r.2) := by
    simp only [fixedRow,fillSigns,lumen_key,discardPrefix_pairBits,BinaryFace.reverse_encode,
      expandedWord,slotWords,List.map_nil]
    rfl
  have switched (r : KeyRow n) :
      switchRow (pairBits (keyList xs,keyWord r)) = expandedWord (keySlots xs r.1,r.2) := by
    simp only [switchRow,fillSigns,extractPrefix_pairBits,discardPrefix_pairBits,
      lumen_key,find_slots,BinaryFace.reverse_encode,expandedWord]
  unfold keyList at switched ⊢
  simp only [expandRows,WordList.map_encode,WordList.mapWith_encode,List.map_map,Function.comp_def,
    fixed,switched,keyExpansion,List.map_append,WordList.encode_append]

theorem expanded_template (p : Policy) (i : Fin p.base.rows) :
    expandedWord (p.slots i,(fun j => p.base.coeff i j),p.base.rhs i) = template p i := by
  simp [expandedWord,template,signedField,integerRow,reverseRow,prismRow,BinaryRow.encode,RationalMatrix.rowEncode]

theorem expand_exact (q : KeyInput) :
    expandRows (keyList q.data) = WordList.encode (List.ofFn (template q.plan)) := by
  rw [expand_rows,← q.agree,policyRows,List.map_ofFn]
  simp only [Function.comp_def,expanded_template]


noncomputable def prepare (x : List Bool) :=
  let rows := expandRows (discardPrefix x)
  let header := pairBits (extractPrefix x,pairBits (WordList.Count.run rows,pairBits (Nat.bits 1,[])))
  let commands := WordList.map (fun _ => []) (discardPrefix x)
  WordList.Fold.pack commands (pairBits (header,rows)) []

noncomputable def prepareProgram : PolyComputes prepare := by
  have rows := discardPrefix_computes.comp expandRowsProgram
  have header := extractPrefix_computes.pair
    ((rows.comp WordList.Count.run_computes).pair (const_computes (pairBits (Nat.bits 1,[]))))
  have commands := discardPrefix_computes.comp (WordList.map_computes (const_computes []))
  have prog := WordList.Fold.pack_computes commands (header.pair rows) (const_computes [])
  unfold prepare
  simpa only [Function.comp_def] using prog

theorem prepare_exact (q : KeyInput) :
    prepare (keyBody q) = prismInput q.plan q.data.length := by
  have e : WordList.map (fun _ => []) (keyList q.data) =
      WordList.encode (List.replicate q.data.length []) := by
    rw [keyList,WordList.map_encode,List.map_const',List.length_map]
  simp only [prepare,keyBody,extractPrefix_pairBits,discardPrefix_pairBits,expand_exact,
    WordList.Count.run_encode,List.length_ofFn,e,prismInput,policyContext,policyHeader]

def budgetWord (a : BudgetJob) := pairBits (Nat.bits a.1,keyBody a.2)

noncomputable def numberWords (x : List Bool) :=
  WordList.Zip.run (pairBits (WordList.Indices.run x,x))

noncomputable def numberProgram : PolyComputes numberWords :=
  (WordList.Indices.run_computes.pair id_computes).comp WordList.Zip.run_computes

theorem number_words (ks : List KeyInput) :
    numberWords (WordList.encode (ks.map keyBody)) =
      WordList.encode ((numberJobs ks).map budgetWord) := by
  rw [numberWords,WordList.Indices.run_encode,WordList.Zip.run_encode,List.length_map,
    List.zip_map,List.map_map]
  rfl

theorem lumen_encoding (q : Question) :
    prismEncoding q = BinaryBoundedDecision.pack q.coeff q.rhs 1 := by
  simp only [prismEncoding,BinaryBoundedDecision.pack,BinaryRow.rowsEncode,List.map_ofFn]
  rfl

theorem lumen_decide (q : Question) :
    BinaryBoundedDecision.run (prismEncoding q) = [beamDecide (opalHeight q) q] := by
  rw [lumen_encoding,BinaryBoundedDecision.run_pack,boundedIntegerDecide,opal_data]
  rfl

theorem lumen_weak : PrismWeak BinaryBoundedDecision.run :=
  beam_prism lumen_decide

theorem lumen_scan (p : Policy) (m : ℕ) (t : List Bool) :
    Nonempty (Turing.TM2OutputsInTime (prismProgram BinaryBoundedDecision.run_computes).program.machine
      (pairBits (prismInput p m,t)) (some (pairBits (decisions p m [],t)))
      ((prismProgram BinaryBoundedDecision.run_computes).time.eval (2*(prismInput p m).length + 1 + t.length))) :=
  prism_weak_machine BinaryBoundedDecision.run_computes lumen_weak p m t

noncomputable def lumenFace (x : List Bool) :=
  buildSigned (WordList.Fold.pack (WordList.Fold.context x) []
    (prismScan BinaryBoundedDecision.run x))

noncomputable def lumenFaceProgram : PolyComputes lumenFace :=
  (WordList.Fold.pack_computes WordList.Fold.context_computes (const_computes [])
    (prismScanProgram BinaryBoundedDecision.run_computes)).comp buildProgram

theorem lumen_face (a : KeyInput) :
    lumenFace (prepare (keyBody a)) = prismEncoding (jobFace a) := by
  rw [prepare_exact,lumenFace,prism_scan (prism_decision lumen_weak),opal_policy,
    prismInput,WordList.Fold.context_pack,build_exact]
  rfl

noncomputable def lumenTest (x : List Bool) :=
  (BinaryBoundedDecision.run (lumenFace (prepare (discardPrefix (discardPrefix x))))).head?.getD false

noncomputable def lumenTestProgram : PolyComputes (fun x => [lumenTest x]) :=
  ((((discardPrefix_computes.comp discardPrefix_computes).comp prepareProgram).comp
    lumenFaceProgram).comp BinaryBoundedDecision.run_computes).comp BitMachine.head_computes

theorem lumen_test (a : BudgetJob) :
    lumenTest (pairBits ([],budgetWord a)) = answer (jobFace a.2) := by
  simp only [lumenTest,budgetWord,discardPrefix_pairBits,lumen_face,lumen_decide,beam_exact]
  rfl

noncomputable def lumenRoute (x : List Bool) :=
  pairBits (WordList.Find.run lumenTest (pairBits ([],numberWords (extractPrefix x))),
    discardPrefix x)

noncomputable def lumenRouteProgram : PolyComputes lumenRoute :=
  (((const_computes []).pair (extractPrefix_computes.comp numberProgram)).comp
    (WordList.Find.run_computes lumenTestProgram)).pair discardPrefix_computes

def lumenResult (a : Option BudgetJob) (t : List Bool) :=
  pairBits (WordList.Find.optionEncode (a.map budgetWord),t)

theorem lumen_route (ks : List KeyInput) (t : List Bool) :
    lumenRoute (wireInput (ks,t)) = lumenResult (selectJob (numberJobs ks)) t := by
  simp only [lumenRoute,wireInput,extractPrefix_pairBits,discardPrefix_pairBits,
    number_words,WordList.Find.run_encode,lumenResult]
  rw [lumen_find budgetWord (fun w => lumenTest (pairBits ([],w))) lumen_test]

theorem lumen_machine (ks : List KeyInput) (t : List Bool) :
    Nonempty (Turing.TM2OutputsInTime lumenRouteProgram.program.machine
      (wireInput (ks,t)) (some (lumenResult (selectJob (numberJobs ks)) t))
      (lumenRouteProgram.time.eval (wireInput (ks,t)).length)) := by
  have h := lumenRouteProgram.outputs (wireInput (ks,t))
  rw [lumen_route] at h
  exact ⟨h⟩

end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

noncomputable def lampMachine (r : ℕ) :=
  Composition.program (slateMachine r) lumenRouteProgram.program

noncomputable def lampCost := lumenRouteProgram.time.comp slateBound + slateCost

def lampJobs {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :=
  numberJobs ((relayTrials G r).map SparseTrial.key)

theorem lamp_graph {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    Nonempty (Turing.TM2OutputsInTime (lampMachine r).machine (flareInput G)
      (some (lumenResult (selectJob (lampJobs G r)) (relaySuffix n)))
      (lampCost.eval (clockCap n r))) := by
  obtain ⟨prior⟩ := slate_machine G r
  have h := lumenRouteProgram.outputs (slateInput G r)
  have he : lumenRoute (slateInput G r) =
      lumenResult (selectJob (lampJobs G r)) (relaySuffix n) := lumen_route _ _
  rw [he] at h
  have last : Turing.TM2OutputsInTime lumenRouteProgram.program.machine (slateInput G r)
      (some (lumenResult (selectJob (lampJobs G r)) (relaySuffix n)))
      (lumenRouteProgram.time.eval (slateBound.eval (clockCap n r))) :=
    ⟨h.toEvalsTo,h.steps_le_m.trans (polynomial_monotone _ (slate_size G r))⟩
  rw [lampCost,Polynomial.eval_add,Polynomial.eval_comp]
  exact ⟨Composition.outputs (slateMachine r) lumenRouteProgram.program prior last⟩

end CorrelationClustering.Astra.Exec.Bits.Radial.Device

#print axioms OAI.MetricKMedianRecovery.Ellipsoid.reverseRow
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.map
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.map_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.WordList.map_encode
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.negEntry
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.negEntry_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.reverse
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.reverse_computes
#print axioms OAI.MetricKMedianRecovery.BitMachine.BinaryFace.reverse_encode
#print axioms CorrelationClustering.Astra.UnitBox.lumen_key
#print axioms CorrelationClustering.Astra.UnitBox.keyTest
#print axioms CorrelationClustering.Astra.UnitBox.keyTestProgram
#print axioms CorrelationClustering.Astra.UnitBox.key_test
#print axioms CorrelationClustering.Astra.UnitBox.findSlots
#print axioms CorrelationClustering.Astra.UnitBox.findSlotsProgram
#print axioms CorrelationClustering.Astra.UnitBox.find_slots
#print axioms CorrelationClustering.Astra.UnitBox.expandedWord
#print axioms CorrelationClustering.Astra.UnitBox.fillSigns
#print axioms CorrelationClustering.Astra.UnitBox.fillSignsProgram
#print axioms CorrelationClustering.Astra.UnitBox.fixedRow
#print axioms CorrelationClustering.Astra.UnitBox.switchRow
#print axioms CorrelationClustering.Astra.UnitBox.switchRowProgram
#print axioms CorrelationClustering.Astra.UnitBox.expandRows
#print axioms CorrelationClustering.Astra.UnitBox.expandRowsProgram
#print axioms CorrelationClustering.Astra.UnitBox.expand_rows
#print axioms CorrelationClustering.Astra.UnitBox.expanded_template
#print axioms CorrelationClustering.Astra.UnitBox.expand_exact
#print axioms CorrelationClustering.Astra.UnitBox.prepare
#print axioms CorrelationClustering.Astra.UnitBox.prepareProgram
#print axioms CorrelationClustering.Astra.UnitBox.prepare_exact
#print axioms CorrelationClustering.Astra.UnitBox.budgetWord
#print axioms CorrelationClustering.Astra.UnitBox.numberWords
#print axioms CorrelationClustering.Astra.UnitBox.numberProgram
#print axioms CorrelationClustering.Astra.UnitBox.number_words
#print axioms CorrelationClustering.Astra.UnitBox.lumen_encoding
#print axioms CorrelationClustering.Astra.UnitBox.lumen_decide
#print axioms CorrelationClustering.Astra.UnitBox.lumen_weak
#print axioms CorrelationClustering.Astra.UnitBox.lumen_scan
#print axioms CorrelationClustering.Astra.UnitBox.lumenFace
#print axioms CorrelationClustering.Astra.UnitBox.lumenFaceProgram
#print axioms CorrelationClustering.Astra.UnitBox.lumen_face
#print axioms CorrelationClustering.Astra.UnitBox.lumenTest
#print axioms CorrelationClustering.Astra.UnitBox.lumenTestProgram
#print axioms CorrelationClustering.Astra.UnitBox.lumen_test
#print axioms CorrelationClustering.Astra.UnitBox.lumenRoute
#print axioms CorrelationClustering.Astra.UnitBox.lumenRouteProgram
#print axioms CorrelationClustering.Astra.UnitBox.lumenResult
#print axioms CorrelationClustering.Astra.UnitBox.lumen_route
#print axioms CorrelationClustering.Astra.UnitBox.lumen_machine
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.lampMachine
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.lampCost
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.lampJobs
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.lamp_graph
