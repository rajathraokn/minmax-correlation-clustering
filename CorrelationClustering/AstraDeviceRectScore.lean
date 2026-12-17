import CorrelationClustering.AstraDeviceWeaveActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rectTerms (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (u p q j : ℕ) :
    List Ratio.Term :=
  let xs := List.finRange n
  let tests := enumerate xs T
  let z := neighbors j
  (tests.map fun x => (1,(indexedCount xs get U z.1.1 u x).1,
    (indexedCount xs get U z.1.2 u x).1)) ++ tests.map (fun _ => (0,p,q))

theorem rect_accept (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (u p q j : ℕ) :
    scoreAccept (UnitBox.scoreFold ((rectTerms get U T u p q j).reverse.map scoreFields)) =
      (indexedScore (List.finRange n) get U T u p q j).1.1 := by
  change judgeBool (scoreOperands _) = _
  rw [score_operands,judge_check]
  simp only [indexedScore,rectTerms,List.map_map,Function.comp_def]

def rectTick (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (m u p q : ℕ) :=
  (meterScan (indexedScore (List.finRange n) get U T u p q) (ticks m)).1.1.1.getD 0

def rectJobs (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (m u p q : ℕ) :=
  (ticks m).map fun j => (rectTerms get U T u p q j).reverse.map scoreFields

theorem rect_tick (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (m u p q : ℕ) :
    winningTick ((rectJobs get U T m u p q).map UnitBox.scoreFold) = rectTick get U T m u p q := by
  let ss := (rectJobs get U T m u p q).map UnitBox.scoreFold
  have e : ss.map scoreAccept =
      trialBits (indexedScore (List.finRange n) get U T u p q) (ticks m) := by
    simp only [ss,rectJobs,trialBits,List.map_map,Function.comp_def,rect_accept]
  have h := win_trial ss 0
  rw [e,trial_ticks,zero_add] at h
  exact h.symm

def rectDistances (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) :=
  let xs := List.finRange n
  (enumerate xs T).map fun x => (enumerate xs U).map fun y => (get y x).1

theorem rect_job (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (m u p q i : ℕ) :
    maskJob p q ((rectDistances get U T).map (distanceCuts m u i)) =
      (rectTerms get U T u p q (midpoint m i).1).reverse.map scoreFields := by
  let xs := List.finRange n
  let z := (neighbors (midpoint m i).1).1
  have h : (rectDistances get U T).map (distanceCuts m u i) =
      (enumerate xs T).map fun x => (scoreMask xs get U z.1 u x,scoreMask xs get U z.2 u x) := by
    obtain ⟨a,b⟩ := distance_cuts m u i
    simp only [rectDistances,distanceCuts,xs,z,scoreMask,List.map_map,Function.comp_def,test_eq,a,b]
  rw [h]
  simp only [maskJob,rectTerms,xs,z,List.map_reverse,List.map_append,List.map_map,
    Function.comp_def,mask_count,mask_frac]

def rectKeys (n : ℕ) (us ts : List ℕ) :=
  ts.map fun x => us.map fun y => squareIndex n y x

def rectScores (n m u p q : ℕ) (us ts : List ℕ) (xs : List ℚ) :=
  let rows := (rectKeys n us ts).map fun row => row.map fun j => xs[j]?.getD 0
  ((distanceMasks m u rows).map (maskJob p q)).map UnitBox.scoreFold

theorem rect_score (read : Query (Fin n)) (U T : Finset (Fin n)) (m u p q : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    rectScores n m u p q (distancePoints U) (distancePoints T) (stretchRows (denseRows read)) =
      (rectJobs get U T m u p q).map UnitBox.scoreFold := by
  intro get
  have eq : ((rectKeys n (distancePoints U) (distancePoints T)).map fun row =>
      row.map fun j => (stretchRows (denseRows read))[j]?.getD 0) = rectDistances get U T := by
    simp only [rectKeys,distancePoints,List.map_map,Function.comp_def,choice_distance,
      rectDistances,get]
  simp only [rectScores,eq,distanceMasks,rectJobs,ticks,List.map_map,Function.comp_def,rect_job]

#print axioms rect_accept
#print axioms rect_tick
#print axioms rect_job
#print axioms rect_score
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
