import CorrelationClustering.AstraDeviceHarvestRow

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def harvestRound (m u : ℕ) (bs ts : Tape) (xs : List ℚ) :=
  let U := flagPoints bs
  let T := flagPoints ts
  let j := winningTick (rectScores bs.length m u 1 2 U T xs)
  let cs := rectOrder bs.length j u U T xs
  (sweepFlags true ts j u xs cs,harvestRow bs ts j u xs cs)

theorem harvest_round (read : Query (Fin n)) (U T : Finset (Fin n)) (m u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let ps := sweepPass get U T m u 1 2
    harvestRound m u (packedMask U) (packedMask T) (stretchRows (denseRows read)) =
      (packedMask (T \ ps.2),(jobs vs U [viewPass ps]).map packedMask) := by
  intro vs get ps
  have len : (packedMask U).length = n := by simp [packedMask]
  simp only [harvestRound,len,flag_points,rect_score,rect_tick,rect_order,harvest_row,
    sweep_flags,if_true,ps,get,vs]

def harvestRounds (k L : ℕ) (bs : Tape) (xs : List ℚ) :
    ℕ → Tape × List Tape → Tape × List Tape
  | 0, a => a
  | j+1, a =>
    let b := harvestRound (2*k) L bs a.1 xs
    harvestRounds k L bs xs j (b.1,a.2 ++ b.2)

theorem harvest_cover (read : Query (Fin n)) (U T : Finset (Fin n)) (k L j : ℕ) (acc : List Tape) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let ps := (sourceCover vs get U L k j T).1.1.1
    (harvestRounds k L (packedMask U) (stretchRows (denseRows read)) j (packedMask T,acc)).2 =
      acc ++ (jobs vs U (ps.map viewPass)).map packedMask := by
  intro vs get ps
  unfold ps
  induction j generalizing T acc with
  | zero => simp [harvestRounds,sourceCover,jobs]
  | succ j ih =>
    rw [harvestRounds,harvest_round,sourceCover]
    dsimp only
    rw [ih]
    simp only [jobs,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc,List.map_append,sweepPass,get,vs]

theorem harvest_grid (read : Query (Fin n)) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    let U := grid.1.2
    let T := (indexedLight vs get U (256*u) M).1
    (harvestRounds k L (packedMask U) (stretchRows (denseRows read)) k (packedMask T,[])).2 =
      (sourceJobs vs U grid.2).1.map packedMask := by
  intro vs get grid U T
  have len : vs.length ≤ n := by simp [vs]
  rw [(sourceJobs_spec (fun i => List.mem_finRange i) (List.nodup_finRange n) len U grid.2).1,
    harvest_cover,List.nil_append]
  rfl

#print axioms harvest_round
#print axioms harvest_cover
#print axioms harvest_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
