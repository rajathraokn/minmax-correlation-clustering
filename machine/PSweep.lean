import PRect
import CorrelationClustering.AstraDeviceSweepGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

noncomputable def sweepCell (b : Bool) (x : Tape) :=
  if b then gateFlag x else
    if flagTest (pairBits (extractPrefix (extractPrefix x),discardPrefix x)) then
      if (gateFlag x).head?.getD false then [false] else [true]
    else [false]

noncomputable def sweepCellProgram (b : Bool) : PolyComputes (sweepCell b) := by
  cases b with
  | true => exact gateFlagProgram
  | false =>
    have a := extractPrefix_computes
    have m := ((a.comp a).pair discardPrefix_computes).comp flagTestProgram
    have h := (gateFlagProgram.comp BitMachine.head_computes).cond
      (const_computes [false]) (const_computes [true])
    exact m.cond h (const_computes [false])

theorem sweep_cell (b : Bool) (bs : Tape) (j u : ℕ) (ps : List ℕ) (xs : List ℚ) (cs : List ℕ) (i : ℕ) :
    sweepCell b (pairBits (gateContext bs j u ps xs cs,i.bits)) =
      [bs[i]?.getD false && (localGate bs.length i j u xs cs == b)] := by
  rw [sweepCell,gate_flag]
  simp only [gateContext,extractPrefix_pairBits,discardPrefix_pairBits,flag_test]
  cases b <;> cases bs[i]?.getD false <;> cases localGate bs.length i j u xs cs <;> rfl

noncomputable def sweepRow (x : Tape) :=
  labelCell x ++ (padCell (pairBits
    (extractPrefix (extractPrefix (extractPrefix x)),discardPrefix x))).reverse

noncomputable def sweepRowProgram : PolyComputes sweepRow := by
  have a := extractPrefix_computes
  have d := (((a.comp a).comp a).pair discardPrefix_computes).comp padCellProgram
  exact labelCellProgram.append (d.comp reverse_computes)

theorem sweep_row (n i : ℕ) (q : ℚ) (xs : List ℚ) (cs : List ℕ) :
    sweepRow (pairBits (labelContext n q xs cs,i.bits)) =
      choiceWord n (localChoice n i q xs cs) ++ (paddedId n i).reverse := by
  rw [sweepRow,label_cell]
  simp only [labelContext,extractPrefix_pairBits,discardPrefix_pairBits,pad_cell]

theorem sweep_encoding (rows : List Tape) (z : Tape) :
    rawRows rows z = WordList.encode (rows.reverse.map List.reverse) ++ z := by
  induction rows generalizing z with
  | nil => rfl
  | cons r rs ih =>
    rw [rawRows,ih,List.reverse_cons,List.map_append,WordList.encode_append,List.append_assoc]
    change _ = _ ++ ((true :: UnitBox.wirePair r.reverse []) ++ z)
    rw [reply_pair,List.cons_append,protect,protect,List.append_nil]

noncomputable def sweepTag (x : Tape) :=
  let d := extractPrefix x
  let v := discardPrefix d
  let u := discardPrefix (extractPrefix v)
  let xs := discardPrefix (discardPrefix (discardPrefix v))
  let n := WordList.lengthBits (extractPrefix (discardPrefix x))
  let q := BinaryRational.encode ((value (rectJudge d) : ℚ) / (value u : ℚ))
  pairBits (pairBits (n,q),pairBits (xs,rectPivots d))

noncomputable def sweepTagProgram : PolyComputes sweepTag := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have v := a.comp b
  have n := (b.comp a).comp WordList.lengthBits_computes
  have u := (v.comp a).comp b
  have q := RatOps.div (RatOps.nat (a.comp rectJudgeProgram)) (RatOps.nat u)
  have xs := ((v.comp b).comp b).comp b
  have h := (n.pair q).pair (xs.pair (a.comp rectPivotsProgram))
  simpa only [sweepTag,Function.comp_def] using h

noncomputable def sweepPack (x : Tape) :=
  let d := extractPrefix x
  let t := extractPrefix (discardPrefix x)
  let is := WordList.Indices.run t
  let g := pairBits (t,pairBits (rectPivots d,rectContext d))
  let tags := WordList.reverse (WordList.mapWith sweepRow (pairBits (sweepTag x,is)))
  let masks := fun b => WordList.mapWith (sweepCell b) (pairBits (g,is))
  let z := discardPrefix (discardPrefix x)
  pairBits (masks true,true :: (tags ++ (false :: pairBits ((flattenWords (masks false)).reverse,z))))

noncomputable def sweepPackProgram : PolyComputes sweepPack := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have t := b.comp a
  have is := t.comp WordList.Indices.run_computes
  have g := t.pair ((a.comp rectPivotsProgram).pair (a.comp rectContextProgram))
  have tags := ((sweepTagProgram.pair is).comp (WordList.mapWith_computes sweepRowProgram)).comp
    WordList.reverse_computes
  have f := fun k => (g.pair is).comp (WordList.mapWith_computes (sweepCellProgram k))
  have y := ((f false).comp flattenWordsProgram).comp reverse_computes
  have z := (const_computes [false]).append (y.pair (b.comp b))
  have h := (f true).pair ((const_computes [true]).append (tags.append z))
  simpa only [sweepPack,Function.comp_def,List.cons_append,List.nil_append] using h

def sweepState (a : Tape × Tape) := pairBits (flagWords a.1,a.2)

theorem sweep_pack (m u : ℕ) (bs ts : Tape) (xs : List ℚ) (z : Tape) (len : bs.length = ts.length) :
    let d := rectInput bs.length m u 1 2 (flagPoints bs) (flagPoints ts) xs
    sweepPack (pairBits (d,sweepState (ts,z))) = sweepState (sweepRound m u bs ts xs z) := by
  intro d
  let j := winningTick (rectScores bs.length m u 1 2 (flagPoints bs) (flagPoints ts) xs)
  let cs := rectOrder bs.length j u (flagPoints bs) (flagPoints ts) xs
  have is : WordList.Indices.run (flagWords ts) = addrWords (List.range ts.length) := by
    rw [flagWords,WordList.Indices.run_encode,List.length_map,addrWords]
  have tag : sweepTag (pairBits (d,sweepState (ts,z))) = labelContext bs.length ((j : ℚ)/u) xs cs := by
    simp only [sweepTag,sweepState,extractPrefix_pairBits,discardPrefix_pairBits,d,
      rect_judge,rect_pivots,flagWords,WordList.lengthBits_encode,List.length_map]
    simp only [rectInput,discardPrefix_pairBits,extractPrefix_pairBits,value_bits,← len]
    rfl
  have g : pairBits (flagWords ts,pairBits (rectPivots d,rectContext d)) =
      gateContext ts j u (flagPoints bs) xs cs := by
    rw [gateContext,← len]
    unfold d
    rw [rect_pivots,rect_context]
  have masks (b : Bool) : WordList.mapWith (sweepCell b)
      (pairBits (gateContext ts j u (flagPoints bs) xs cs,addrWords (List.range ts.length))) =
      flagWords (sweepFlags b ts j u xs cs) := by
    simp only [addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,sweep_cell,
      sweepFlags,flagWords]
  have rows : WordList.reverse (WordList.mapWith sweepRow
      (pairBits (labelContext bs.length ((j : ℚ)/u) xs cs,addrWords (List.range ts.length)))) =
      WordList.encode ((sweepLabels bs.length j u xs cs).reverse.map List.reverse) := by
    simp only [addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,sweep_row,
      WordList.reverse_encode,sweepLabels,← len,List.map_reverse,List.reverse_append,List.reverse_reverse]
  have f (t : Tape) : flattenWords (flagWords t) = t := by
    rw [flagWords,flatten_words]
    induction t <;> simp [*]
  rw [sweepPack,tag]
  simp only [sweepState,discardPrefix_pairBits,extractPrefix_pairBits,is,g,masks,rows,f]
  change _ = pairBits (flagWords (sweepFlags true ts j u xs cs),
    blockFeed (sweepFlags false ts j u xs cs,sweepLabels bs.length j u xs cs) z)
  rw [blockFeed,sweep_encoding,← reply_pair]
  rfl

#print axioms sweepCell
#print axioms sweepCellProgram
#print axioms sweep_cell
#print axioms sweepRow
#print axioms sweepRowProgram
#print axioms sweep_row
#print axioms sweep_encoding
#print axioms sweepTag
#print axioms sweepTagProgram
#print axioms sweepPack
#print axioms sweepPackProgram
#print axioms sweepState
#print axioms sweep_pack
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
