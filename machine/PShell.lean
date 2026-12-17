import PHusk
import CorrelationClustering.AstraDeviceShellJob

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

noncomputable def shellItem (x : Tape) :=
  true :: false :: pairBits ((flattenWords (discardPrefix x)).reverse,[])

noncomputable def shellItemProgram : PolyComputes shellItem := by
  have y := (discardPrefix_computes.comp flattenWordsProgram).comp reverse_computes
  have h := (const_computes [true,false]).append (y.pair (const_computes []))
  simpa only [shellItem,Function.comp_def,List.cons_append,List.nil_append] using h

theorem shell_item (bs : Tape) :
    shellItem (pairBits ([],flagWords bs)) = true :: false :: protect bs.reverse [] := by
  have h : flattenWords (flagWords bs) = bs := by
    rw [flagWords,flatten_words]
    induction bs <;> simp [*]
  rw [shellItem,discardPrefix_pairBits,h,← reply_pair]
  rfl

noncomputable def shellEncode (x : Tape) :=
  flattenWords (WordList.mapWith shellItem (pairBits ([],WordList.reverse x)))

noncomputable def shellEncodeProgram : PolyComputes shellEncode := by
  have m := (const_computes []).pair WordList.reverse_computes
  have h := (m.comp (WordList.mapWith_computes shellItemProgram)).comp flattenWordsProgram
  simpa only [shellEncode,Function.comp_def] using h

theorem shell_encode (ms : List Tape) :
    shellEncode (harvestList ms) = shellTable ms := by
  simp only [shellEncode,harvestList,WordList.reverse_encode,← List.map_reverse,
    WordList.mapWith_encode,flatten_words,List.map_map,Function.comp_def,shell_item,shellTable,
    List.flatMap_def]

noncomputable def shellRun (x : Tape) :=
  let d := discardPrefix x
  let f := denseLift d
  let layer := pairBits (buildRemain f,huskRun f)
  let data := sproutFeed x ++ (shellEncode (cullFeed x) ++ (false :: layer))
  pairBits (pairBits (data.reverse,storageRun (flagData d)),[])

noncomputable def shellProgram : PolyComputes shellRun := by
  have f := discardPrefix_computes.comp denseLiftProgram
  have layer := (f.comp buildRemainProgram).pair (f.comp huskProgram)
  have tail := (const_computes [false]).append layer
  have data := sproutFeedProgram.append ((cullFeedProgram.comp shellEncodeProgram).append tail)
  have matrix := (discardPrefix_computes.comp flagDataProgram).comp storageProgram
  have h := ((data.comp reverse_computes).pair matrix).pair (const_computes [])
  simpa only [shellRun,Function.comp_def,List.cons_append,List.nil_append] using h

theorem shell_run (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    shellRun (sproutSeed k L M (denseRequest k K Z (packedMask S) (denseRows read))) =
      shellJob k K Z L M (packedMask S) (denseRows read) := by
  have d : flagData (denseRequest k K Z (packedMask S) (denseRows read)) =
      pairBits (flagWords (packedMask S),UnitBox.wireRow (denseRows read)) := by
    simp only [flagData,denseRequest,flagRequest,discardPrefix_pairBits]
  rw [shellRun,sprout_feed,cull_feed,shell_encode,sproutSeed,discardPrefix_pairBits,d,
    storage_run,dense_lift,build_remain,husk_run]
  simp only [shellJob,shellPayload,← reply_pair]
  rfl

theorem shell_heavy (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let k := (startWord n r).1.1
    shellRun (sproutSeed k (lightZ k Z) (min B n)
      (denseRequest k K Z (packedMask S) (denseRows read))) =
      protect (heavyInput read S B r K Z).2.2.2 [] := by
  intro k
  rw [shell_run,shell_job]

#print axioms shellItem
#print axioms shellItemProgram
#print axioms shell_item
#print axioms shellEncode
#print axioms shellEncodeProgram
#print axioms shell_encode
#print axioms shellRun
#print axioms shellProgram
#print axioms shell_run
#print axioms shell_heavy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
