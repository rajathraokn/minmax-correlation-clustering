import PCull
import CorrelationClustering.AstraDeviceHuskLayer

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

open BinaryPhaseFirst

noncomputable def huskLabels (x : Tape) :=
  let m := extractPrefix (flagData x)
  let row := (discardPrefix (extractPrefix (discardPrefix (flagData x)))).tail
  let ctx := pairBits (pairBits (WordList.lengthBits m,labelRadius x),pairBits (row,centersRun x))
  WordList.mapWith labelCell (pairBits (ctx,WordList.Indices.run m))

noncomputable def huskLabelsProgram : PolyComputes huskLabels := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have m := flagDataProgram.comp a
  have row := (((flagDataProgram.comp b).comp a).comp b).comp WordOperations.tail_computes
  have ctx := ((m.comp WordList.lengthBits_computes).pair labelRadiusProgram).pair (row.pair centersProgram)
  have p := (ctx.pair (m.comp WordList.Indices.run_computes)).comp
    (WordList.mapWith_computes labelCellProgram)
  simpa only [huskLabels,Function.comp_def] using p

theorem husk_labels (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :
    huskLabels (flagRequest k K Z bs (distReply 0 xs [])) = WordList.encode (huskWords k K Z bs xs) := by
  have ce : centersRun (flagRequest k K Z bs (distReply 0 xs [])) =
      addrWords (orderedIds k K Z bs xs) := by
    rw [centersRun,Function.comp_apply,Function.comp_apply,flags_vertices,vertex_context,
      context_order,orderedIds,centerList]
  have d : flagData (flagRequest k K Z bs (distReply 0 xs [])) =
      pairBits (flagWords bs,distReply 0 xs []) := by
    simp only [flagData,flagRequest,discardPrefix_pairBits]
  rw [huskLabels,ce,label_radius,d]
  simp only [distReply,extractPrefix_pairBits,discardPrefix_pairBits,List.tail_cons,flagWords,
    WordList.lengthBits_encode,List.length_map,WordList.Indices.run_encode,WordList.mapWith_encode,
    List.map_map,Function.comp_def,huskWords]
  apply congrArg WordList.encode
  apply List.map_congr_left
  intro i _
  exact label_cell _ _ _ _ _

noncomputable def huskFrame (x : Tape) :=
  flattenWords (WordList.mapWith (fun y => pairBits (discardPrefix y,[])) (pairBits ([],x)))

noncomputable def huskFrameProgram : PolyComputes huskFrame := by
  have f := discardPrefix_computes.pair (const_computes [])
  have h := (((const_computes []).pair id_computes).comp
    (WordList.mapWith_computes f)).comp flattenWordsProgram
  simpa only [huskFrame,Function.comp_def,id_eq] using h

theorem husk_frame (ws : List Tape) :
    huskFrame (WordList.encode ws) = huskOptions ws := by
  simp only [huskFrame,WordList.mapWith_encode,flatten_words,discardPrefix_pairBits]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,List.flatten_cons,ih,huskOptions,List.flatMap_cons]
    rw [← reply_pair]
    rfl

noncomputable def huskSize (x : Tape) :=
  let w := RawUnary.run (plusOne (WordList.lengthBits x))
  WordList.Count.run x ++ (false :: (w ++ w ++ [false]))

noncomputable def huskSizeProgram : PolyComputes huskSize := by
  have w := (WordList.lengthBits_computes.comp plusOneProgram).comp RawUnary.run_computes
  have f := const_computes [false]
  have h := WordList.Count.run_computes.append (f.append ((w.append w).append f))
  simpa only [huskSize,Function.comp_def,List.cons_append,List.nil_append] using h

theorem husk_size (bs : Tape) : huskSize (flagWords bs) = touchHeader bs.length [] := by
  simp only [huskSize,flagWords,WordList.Count.run_encode,WordList.lengthBits_encode,List.length_map,
    plusOne,value_bits,RawUnary.run,touchHeader,heavyWidth,unary,labelWidth,Nat.size_eq_bits_len,
    two_mul,List.replicate_add]

noncomputable def huskBit (x : Tape) :=
  let v := extractPrefix x
  [true,flagTest (pairBits (extractPrefix v,discardPrefix x)),
    flagTest (pairBits (discardPrefix v,discardPrefix x))]

noncomputable def huskBitProgram : PolyComputes huskBit := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have l := ((a.comp a).pair b).comp flagTestProgram
  have r := ((a.comp b).pair b).comp flagTestProgram
  have h := (const_computes [true]).append (l.append r)
  simpa only [huskBit,Function.comp_def,List.cons_append,List.nil_append] using h

noncomputable def huskMerge (x : Tape) :=
  let vs := WordList.reverse (WordList.Indices.run (extractPrefix x))
  flattenWords (WordList.mapWith huskBit (pairBits (x,vs))) ++ [false]

noncomputable def huskMergeProgram : PolyComputes huskMerge := by
  have vs := (extractPrefix_computes.comp WordList.Indices.run_computes).comp WordList.reverse_computes
  have p := ((id_computes.pair vs).comp (WordList.mapWith_computes huskBitProgram)).comp flattenWordsProgram
  have h := p.append (const_computes [false])
  simpa only [huskMerge,Function.comp_def,id_eq] using h

theorem husk_merge (bs us : Tape) :
    huskMerge (pairBits (flagWords bs,flagWords us)) = huskPairs bs us := by
  have vs : WordList.reverse (WordList.Indices.run (flagWords bs)) = addrWords (List.range bs.length).reverse := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,WordList.reverse_encode,addrWords,
      List.map_reverse]
  rw [huskMerge,extractPrefix_pairBits,vs,addrWords,WordList.mapWith_encode,flatten_words]
  simp only [List.map_map,Function.comp_def,huskBit,extractPrefix_pairBits,discardPrefix_pairBits,
    flag_test,huskPairs,List.flatMap_def]

noncomputable def huskRun (x : Tape) :=
  let m := extractPrefix (flagData x)
  huskFrame (huskLabels x) ++ (huskSize m).reverse ++ (huskMerge (pairBits (m,keepWords x))).reverse

noncomputable def huskProgram : PolyComputes huskRun := by
  have m := flagDataProgram.comp extractPrefix_computes
  have h := (huskLabelsProgram.comp huskFrameProgram).append ((m.comp huskSizeProgram).comp reverse_computes)
  have p := h.append (((m.pair keepWordsProgram).comp huskMergeProgram).comp reverse_computes)
  simpa only [huskRun,Function.comp_def] using p

theorem husk_run (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :
    huskRun (flagRequest k K Z bs (distReply 0 xs [])) = huskLayer k K Z bs xs := by
  rw [huskRun,husk_labels,keep_words,husk_frame]
  simp only [flagRequest,flagData,discardPrefix_pairBits,extractPrefix_pairBits,husk_size,husk_merge,
    huskLayer]

#print axioms huskLabels
#print axioms huskLabelsProgram
#print axioms husk_labels
#print axioms huskFrame
#print axioms huskFrameProgram
#print axioms husk_frame
#print axioms huskSize
#print axioms huskSizeProgram
#print axioms husk_size
#print axioms huskBit
#print axioms huskBitProgram
#print axioms huskMerge
#print axioms huskMergeProgram
#print axioms husk_merge
#print axioms huskRun
#print axioms huskProgram
#print axioms husk_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
