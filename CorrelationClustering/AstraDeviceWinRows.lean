import CorrelationClustering.AstraDevicePivotGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def scoreAccept (s : UnitBox.ScoreRow) := decide (s.1 ≤ s.2.1)

def firstScore (ss : List UnitBox.ScoreRow) :=
  (List.range ss.length).find? fun i => (ss[i]?.map scoreAccept).getD false

def winningTick (ss : List UnitBox.ScoreRow) :=
  ((firstScore ss).map fun i => 2*(ss.length+i)+1).getD 0

theorem win_first (s : UnitBox.ScoreRow) (ss : List UnitBox.ScoreRow) :
    firstScore (s::ss) =
      if scoreAccept s then some 0 else (firstScore ss).map Nat.succ := by
  simp only [firstScore,List.length_cons,List.range_succ_eq_map,List.find?_cons,List.find?_map,
    Function.comp_def,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.getD_some]
  cases scoreAccept s <;> rfl

theorem win_trial (ss : List UnitBox.ScoreRow) (p : ℕ) :
    trialValue true p (ss.map scoreAccept) =
      ((firstScore ss).map fun i => 2*(p+ss.length+i)+1).getD 0 := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih =>
    rw [win_first,List.map_cons,trialValue]
    cases h : scoreAccept s
    · simp only [Bool.not_false,Bool.and_self,ite_true,Bool.false_eq_true,ite_false,ih]
      cases firstScore ss <;> simp
      omega
    · simp [trial_hit]
      omega

theorem win_tick (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    winningTick ((scoreJobs get S m u k).map UnitBox.scoreFold) = chosenTick get S m u k := by
  rw [← (trial_grid get S m u k).2,← judge_grid,← score_jobs]
  have e := win_trial ((scoreJobs get S m u k).map UnitBox.scoreFold) 0
  simp only [List.map_map,Function.comp_def,zero_add,List.length_map] at e
  simp only [winningTick,List.map_map,Function.comp_def,List.length_map]
  exact e.symm

theorem win_ball (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (j : ℤ)
    (u : ℕ) (x : Fin n) :
    (indexedBall (List.finRange n) get S j u x).1 =
      S.filter (fun y => (get y x).1 ≤ (j : ℚ)/u) := by
  ext y
  by_cases h : y ∈ S
  · rw [ball_row get S j u x y h]
    simp [probeAt,test_eq,h]
  · simp [indexedBall,enumerate,List.mem_map,h,probeAt]

theorem win_window (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (j u : ℕ)
    (x : Fin n) :
    let w := indexedWindow (List.finRange n) get S j u
    let outer := S.filter fun y => (get y x).1 ≤ ((j : ℚ)+1)/u
    w.1.1 x = outer.filter (fun y => ¬ (get y x).1 ≤ ((j : ℚ)-1)/u) ∧ w.1.2 x = outer := by
  simp only [indexedWindow,memo_row,win_ball,(neighbors_spec _).1]
  push_cast
  constructor
  · ext y
    simp only [Finset.mem_sdiff,Finset.mem_filter]
    tauto
  · rfl

def activeRows (n j u : ℕ) (pts : List ℕ) (xs : List ℚ) :=
  pts.map fun x =>
    let d := fun y => xs[squareIndex n y x]?.getD 0
    let outer := pts.filter fun y => decide (d y ≤ ((j : ℚ)+1)/u)
    (outer.filter (fun y => !(decide (d y ≤ ((j : ℚ)-1)/u))),outer)

theorem win_rows (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (j u : ℕ) :
    let get := (meterMatrix (List.finRange n) (slotQuery r v fee)).1
    let w := indexedWindow (List.finRange n) get S j u
    activeRows n j u (distancePoints S) (List.ofFn v) = pivotRows w.1.1 w.1.2 S := by
  intro get w
  unfold w pivotRows pivotRow
  simp only [activeRows,distancePoints,List.map_map,Function.comp_def,List.filter_map,
    ← offset_index r,distance_read r v fee,
    (win_window get S j u _).1,(win_window get S j u _).2,enum_filter,decide_not]
  rfl

#print axioms win_first
#print axioms win_trial
#print axioms win_tick
#print axioms win_ball
#print axioms win_window
#print axioms win_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
