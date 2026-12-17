import CorrelationClustering.AstraDeviceJudgeScore

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def gridPairs (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let T := (enumerate xs S).toFinset
  (ticks m).map fun j => judgeTerms (scoreTerms xs get T u k m j)

theorem judge_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    (gridPairs get S m u k).map judgeBool = gridTrials get S m u k := by
  simp only [gridPairs,gridTrials,trialBits,List.map_map,Function.comp_def,judge_score]

theorem judge_charge (read : Query (Fin n)) (S : Finset (Fin n)) (m u k Z : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    judgeWork (gridPairs get S m u k)+1 ≤ radixSize read m k Z ^ 6 := by
  intro get
  let H := radixSize read m k Z
  have hn : 16*((List.finRange n).length+1) ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  rw [List.length_finRange] at hn
  have hm : 16*(m+1) ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hz : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hk : 524288*(k+1) ≤ H := (Nat.le_mul_of_pos_right _ (Nat.succ_pos Z)).trans hz
  have big : 16 ≤ H := by omega
  apply judge_total big
  · simp only [gridPairs,ticks,List.length_map,List.length_range]
    omega
  · intro q hq
    unfold gridPairs at hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨len,ok⟩ := judge_small (H := H) get (enumerate (List.finRange n) S).toFinset
      u k m j (by omega) (by omega) (by omega)
    exact judge_term_fee big _ len ok

#print axioms judge_grid
#print axioms judge_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
