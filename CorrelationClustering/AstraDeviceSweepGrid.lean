import CorrelationClustering.AstraDeviceSweepLabels

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sweepRound (m u : ℕ) (bs ts : Tape) (xs : List ℚ) (z : Tape) :=
  let U := flagPoints bs
  let T := flagPoints ts
  let j := winningTick (rectScores bs.length m u 1 2 U T xs)
  let cs := rectOrder bs.length j u U T xs
  let labels := sweepLabels bs.length j u xs cs
  let flags := fun b => sweepFlags b ts j u xs cs
  (flags true,blockFeed (flags false,labels) z)

theorem sweep_round (read : Query (Fin n)) (U T : Finset (Fin n)) (m u : ℕ) (z : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    let ps := sweepPass get U T m u 1 2
    sweepRound m u (packedMask U) (packedMask T) (stretchRows (denseRows read)) z =
      (packedMask (T \ ps.2),blocksFeed (passBlocks [ps]) z) := by
  intro get ps
  have len : (packedMask U).length = n := by simp [packedMask]
  simp only [sweepRound,len,flag_points,rect_score,rect_tick,rect_order,sweep_labels,
    sweep_flags,if_true,Bool.false_eq_true,if_false,passBlocks,List.map_cons,List.map_nil,blocksFeed]
  rfl

def sweepRounds (k L : ℕ) (bs : Tape) (xs : List ℚ) : ℕ → Tape × Tape → Tape × Tape
  | 0, a => a
  | j+1, a => sweepRounds k L bs xs j (sweepRound (2*k) L bs a.1 xs a.2)

theorem sweep_cover (read : Query (Fin n)) (U T : Finset (Fin n)) (k L j : ℕ) (z : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    let ps := (sourceCover (List.finRange n) get U L k j T).1.1.1
    (sweepRounds k L (packedMask U) (stretchRows (denseRows read)) j (packedMask T,z)).2 =
      blocksFeed (passBlocks ps) z := by
  intro get ps
  unfold ps
  induction j generalizing T z with
  | zero => rfl
  | succ j ih =>
    rw [sweepRounds,sweep_round,sourceCover]
    dsimp only
    rw [ih]
    simp only [sweepPass,passBlocks,List.map_cons,List.map_nil,blocksFeed,get]

theorem sweep_grid (read : Query (Fin n)) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let U := grid.1.2
    let T := (indexedLight xs get U (256*u) M).1
    (sweepRounds k L (packedMask U) (stretchRows (denseRows read)) k (packedMask T,[false])).2 =
      passRaw grid.2 := by
  intro xs get grid U T
  exact sweep_cover read U T k L k [false]

#print axioms sweep_round
#print axioms sweep_cover
#print axioms sweep_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
