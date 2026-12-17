import PWeave
import CorrelationClustering.AstraDeviceRectSet

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

variable {n : ℕ}

def rectInput (n m u p q : ℕ) (us ts : List ℕ) (xs : List ℚ) :=
  pairBits (pairBits (p.bits,q.bits),pairBits (pairBits (trialList m,u.bits),
    pairBits (vertexInput n us,pairBits (addrWords ts,RationalArray.encode xs))))

noncomputable def rectPrepare (x : Tape) :=
  let v := discardPrefix x
  let z := discardPrefix v
  let t := discardPrefix z
  let js := WordList.mapWith indexRow (pairBits (extractPrefix z,extractPrefix t))
  let data := pairBits (pairBits ([],true :: discardPrefix t),[])
  let rows := distSquare (pairBits (js,data))
  pairBits (extractPrefix x,probeAll (pairBits (extractPrefix v,rows)))

noncomputable def rectPrepareProgram : PolyComputes rectPrepare := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have e := const_computes []
  have z := b.comp b
  have t := z.comp b
  have js := ((z.comp a).pair (t.comp a)).comp (WordList.mapWith_computes rowProgram)
  have w := (e.pair ((const_computes [true]).append (t.comp b))).pair e
  have rows := (js.pair w).comp squareProgram
  have h := a.pair (((b.comp a).pair rows).comp allProgram)
  simpa only [rectPrepare,Function.comp_def,List.singleton_append] using h

theorem rect_prepare (n m u p q : ℕ) (us ts : List ℕ) (xs : List ℚ) :
    rectPrepare (rectInput n m u p q us ts xs) =
      maskInput (p,q,distanceMasks m u ((rectKeys n us ts).map fun row =>
        row.map fun i => xs[i]?.getD 0)) := by
  have h : WordList.mapWith indexRow (pairBits (vertexInput n us,addrWords ts)) =
      squareWords (rectKeys n us ts) := by
    simp only [addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,
      index_row,squareWords,rectKeys]
  have d : pairBits (pairBits ([],true :: RationalArray.encode xs),[]) = distReply 0 xs [] := by
    rw [distReply,Nat.zero_bits]
  simp only [rectPrepare,rectInput,discardPrefix_pairBits,extractPrefix_pairBits,h,d,
    dist_square,probe_all,maskInput]

noncomputable def rectJudge := tickWord ∘ (WordList.mapWith (UnitBox.scoreRun ∘ maskPrepare) ∘ rectPrepare)

noncomputable def rectJudgeProgram : PolyComputes rectJudge :=
  (rectPrepareProgram.comp maskProgram).comp tickWordProgram

theorem rect_judge (n m u p q : ℕ) (us ts : List ℕ) (xs : List ℚ) :
    rectJudge (rectInput n m u p q us ts xs) =
      (winningTick (rectScores n m u p q us ts xs)).bits := by
  rw [rectJudge,Function.comp_apply,Function.comp_apply,rect_prepare,mask_run,maskOutput,tick_word]
  rfl

noncomputable def rectContext (x : Tape) :=
  let v := discardPrefix x
  let z := discardPrefix v
  let u := discardPrefix (extractPrefix v)
  let row := discardPrefix (discardPrefix z)
  pairBits (calcBounds (pairBits (rectJudge x,u)),pairBits (extractPrefix z,row))

noncomputable def rectContextProgram : PolyComputes rectContext := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := b.comp b
  have u := (b.comp a).comp b
  have row := (z.comp b).comp b
  have h := ((rectJudgeProgram.pair u).comp boundsProgram).pair ((z.comp a).pair row)
  simpa only [rectContext,Function.comp_def] using h

theorem rect_context (n m u p q : ℕ) (us ts : List ℕ) (xs : List ℚ) :
    rectContext (rectInput n m u p q us ts xs) =
      rangeContext n (winningTick (rectScores n m u p q us ts xs)) u us xs := by
  rw [rectContext,rect_judge]
  simp only [rectInput,discardPrefix_pairBits,extractPrefix_pairBits,calcBounds,value_bits,
    rangeContext]

noncomputable def rectPivots (x : Tape) :=
  let z := discardPrefix (discardPrefix x)
  let ids := discardPrefix (extractPrefix z)
  let ts := extractPrefix (discardPrefix z)
  orderRun (pairBits (ids,WordList.mapWith windowCell (pairBits (rectContext x,ts))))

noncomputable def rectPivotsProgram : PolyComputes rectPivots := by
  have a := extractPrefix_computes
  have b := discardPrefix_computes
  have z := b.comp b
  have ids := (z.comp a).comp b
  have ts := (z.comp b).comp a
  have rows := (rectContextProgram.pair ts).comp (WordList.mapWith_computes windowCellProgram)
  have h := (ids.pair rows).comp orderProgram
  simpa only [rectPivots,Function.comp_def] using h

theorem rect_pivots (n m u p q : ℕ) (us ts : List ℕ) (xs : List ℚ) :
    rectPivots (rectInput n m u p q us ts xs) =
      addrWords (rectOrder n (winningTick (rectScores n m u p q us ts xs)) u us ts xs) := by
  rw [rectPivots,rect_context,rectOrder,← order_run]
  simp only [rectInput,discardPrefix_pairBits,extractPrefix_pairBits,vertexInput,pivotInput,
    pivotWords,addrWords,WordList.mapWith_encode,List.map_map,Function.comp_def,window_cell,rectRows]

theorem rect_decision (read : Query (Fin n)) (U T : Finset (Fin n)) (m u p q : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let x := rectInput n m u p q (distancePoints U) (distancePoints T) (stretchRows (denseRows read))
    rectJudge x = (rectTick get U T m u p q).bits ∧
    rectPivots x = addrWords ((rectCenters get U T m u p q).map Fin.val) := by
  intro get x
  simp only [x,rect_judge,rect_pivots,rect_score,rect_tick,rect_order]
  exact ⟨rfl,rfl⟩

#print axioms rectInput
#print axioms rectPrepare
#print axioms rectPrepareProgram
#print axioms rect_prepare
#print axioms rectJudge
#print axioms rectJudgeProgram
#print axioms rect_judge
#print axioms rectContext
#print axioms rectContextProgram
#print axioms rect_context
#print axioms rectPivots
#print axioms rectPivotsProgram
#print axioms rect_pivots
#print axioms rect_decision
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
