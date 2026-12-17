import PSweep
import CorrelationClustering.AstraDevicePeripheryActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

def peripheryKey (n x L : ℕ) (xs : List ℚ) :=
  pairBits (pairBits (BinaryRational.encode ((1 : ℚ)/L),pairBits (n.bits,x.bits)),RationalArray.encode xs)

noncomputable def peripheryTest (x : Tape) :=
  let v := extractPrefix x
  let c := extractPrefix v
  let i := discardPrefix c
  let w := pairBits (pairBits (extractPrefix i,discardPrefix x),discardPrefix v)
  nearBit (pairBits (pairBits (extractPrefix c,w),discardPrefix i))

noncomputable def peripheryTestProgram : PolyComputes (fun x => [peripheryTest x]) := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := a.comp a
  have i := c.comp b
  have w := ((i.comp a).pair b).pair (a.comp b)
  have h := (((c.comp a).pair w).pair (i.comp b)).comp nearProgram
  simpa only [peripheryTest,Function.comp_def] using h

theorem periphery_test (n x y L : ℕ) (xs : List ℚ) :
    peripheryTest (pairBits (peripheryKey n x L xs,y.bits)) =
      decide (xs[squareIndex n x y]?.getD 0 ≤ (1 : ℚ)/L) := by
  simp only [peripheryTest,peripheryKey,extractPrefix_pairBits,discardPrefix_pairBits]
  exact near_bit _ n y x xs

def peripheryInput (bs : Tape) (L M : ℕ) (xs : List ℚ) :=
  pairBits (pairBits (L.bits,M.bits),pairBits (flagWords bs,RationalArray.encode xs))

noncomputable def peripheryCell (x : Tape) :=
  let v := extractPrefix x
  let c := extractPrefix v
  let row := discardPrefix v
  let bs := extractPrefix row
  let q := BinaryRational.encode ((1 : ℚ)/(value (extractPrefix c) : ℚ))
  let ix := pairBits (WordList.lengthBits bs,discardPrefix x)
  let key := pairBits (pairBits (q,ix),discardPrefix row)
  let near := WordList.filterWith peripheryTest (pairBits (key,selectVertices bs))
  if flagTest (pairBits (bs,discardPrefix x)) then
    [decide (value (WordList.lengthBits near) ≤ value (discardPrefix c))]
  else [false]

noncomputable def peripheryCellProgram : PolyComputes peripheryCell := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have c := a.comp a
  have row := a.comp b
  have bs := row.comp a
  have q := RatOps.div (const_computes (BinaryRational.encode 1)) (RatOps.nat (c.comp a))
  have ix := (bs.comp WordList.lengthBits_computes).pair b
  have key := (q.pair ix).pair (row.comp b)
  have f := (key.pair (bs.comp selectProgram)).comp (WordList.filterWith_computes peripheryTestProgram)
  have h := ((bs.pair b).comp flagTestProgram).cond
    (NatOps.le (f.comp WordList.lengthBits_computes) (c.comp b)) (const_computes [false])
  simpa only [peripheryCell,Function.comp_def] using h

theorem periphery_cell (bs : Tape) (L M i : ℕ) (xs : List ℚ) :
    peripheryCell (pairBits (peripheryInput bs L M xs,i.bits)) =
      [bs[i]?.getD false && decide ((peripheryRow bs.length i L (flagPoints bs) xs).length ≤ M)] := by
  have len : WordList.lengthBits (flagWords bs) = bs.length.bits := by
    rw [flagWords,WordList.lengthBits_encode,List.length_map]
  have e : WordList.filterWith peripheryTest
      (pairBits (peripheryKey bs.length i L xs,addrWords (flagPoints bs))) =
      addrWords (peripheryRow bs.length i L (flagPoints bs) xs) := by
    simp only [addrWords,WordList.filterWith_encode,List.filter_map,Function.comp_def,
      periphery_test,peripheryRow]
  simp only [peripheryCell,peripheryInput,discardPrefix_pairBits,extractPrefix_pairBits,
    flag_test,select_vertices,value_bits,len]
  unfold peripheryKey at e
  rw [e,addrWords,WordList.lengthBits_encode,List.length_map,value_bits]
  cases bs[i]?.getD false <;> simp

noncomputable def peripheryRun (x : Tape) :=
  WordList.mapWith peripheryCell
    (pairBits (x,WordList.Indices.run (extractPrefix (discardPrefix x))))

noncomputable def peripheryProgram : PolyComputes peripheryRun := by
  have p := (id_computes.pair ((discardPrefix_computes.comp extractPrefix_computes).comp
    WordList.Indices.run_computes)).comp (WordList.mapWith_computes peripheryCellProgram)
  simpa only [peripheryRun,Function.comp_def,id_eq] using p

theorem periphery_run (bs : Tape) (L M : ℕ) (xs : List ℚ) :
    peripheryRun (peripheryInput bs L M xs) = flagWords (peripheryMask bs L M xs) := by
  have e : extractPrefix (discardPrefix (peripheryInput bs L M xs)) = flagWords bs := by
    rw [peripheryInput,discardPrefix_pairBits,extractPrefix_pairBits]
  simp only [peripheryRun,e,flagWords,WordList.Indices.run_encode,List.length_map,
    WordList.mapWith_encode,List.map_map,Function.comp_def,periphery_cell,peripheryMask]

noncomputable def keepWords (x : Tape) :=
  let bs := extractPrefix (flagData x)
  let ctx := pairBits (bs,pairBits (centersRun x,vertexContext (flagsToVertices x)))
  WordList.mapWith gateFlag (pairBits (ctx,WordList.Indices.run bs))

noncomputable def keepWordsProgram : PolyComputes keepWords := by
  have bs := flagDataProgram.comp extractPrefix_computes
  have ctx := bs.pair (centersProgram.pair (flagsProgram.comp vertexContextProgram))
  have p := (ctx.pair (bs.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes gateFlagProgram)
  simpa only [Function.comp_def,keepWords] using p

theorem keep_words (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :
    keepWords (flagRequest k K Z bs (distReply 0 xs [])) = flagWords (localRemain k K Z bs xs) := by
  have ce : centersRun (flagRequest k K Z bs (distReply 0 xs [])) =
      addrWords (orderedIds k K Z bs xs) := by
    rw [centersRun,Function.comp_apply,Function.comp_apply,flags_vertices,vertex_context,
      context_order,orderedIds,centerList]
  have d : extractPrefix (flagData (flagRequest k K Z bs (distReply 0 xs []))) = flagWords bs := by
    simp only [flagData,flagRequest,discardPrefix_pairBits,extractPrefix_pairBits]
  have e : WordList.Indices.run (flagWords bs) = addrWords (List.range bs.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  rw [keepWords,ce,d,flags_vertices,vertex_context,e]
  let ctx := gateContext bs (localTick k K Z bs xs) (128*Z) (flagPoints bs) xs (orderedIds k K Z bs xs)
  change WordList.mapWith gateFlag (pairBits (ctx,addrWords (List.range bs.length))) = _
  rw [addrWords,WordList.mapWith_encode,List.map_map]
  simp only [ctx,Function.comp_def,gate_flag,localRemain,flagWords,List.map_map]

#print axioms peripheryKey
#print axioms peripheryTest
#print axioms peripheryTestProgram
#print axioms periphery_test
#print axioms peripheryInput
#print axioms peripheryCell
#print axioms peripheryCellProgram
#print axioms periphery_cell
#print axioms peripheryRun
#print axioms peripheryProgram
#print axioms periphery_run
#print axioms keepWords
#print axioms keepWordsProgram
#print axioms keep_words
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
