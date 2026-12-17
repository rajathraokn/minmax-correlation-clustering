import CorrelationClustering.AstraDeviceJudgeRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def scoreTerms (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (T : Finset (Fin n)) (u k m j : ℕ) : List Ratio.Term :=
  let tests := enumerate xs T
  let z := neighbors j
  (tests.map fun x => (1,(indexedCount xs get T z.1.1 u x).1,
    (indexedCount xs get T z.1.2 u x).1)) ++ tests.map (fun _ => (0,k,m))

theorem judge_score (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (T : Finset (Fin n)) (u k m j : ℕ) :
    judgeBool (judgeTerms (scoreTerms xs get T u k m j)) =
      (indexedScore xs get T T u k m j).1.1 := by
  rw [judge_check]
  simp only [indexedScore,scoreTerms,List.map_map,Function.comp_def]

theorem judge_count (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (T : Finset (Fin n)) (u : ℕ) (j : ℤ) (x : Fin n) :
    (indexedCount xs get T j u x).1 ≤ xs.length := by
  apply le_trans _ (show (enumerate xs T).length ≤ xs.length from List.length_filter_le _ _)
  unfold indexedCount
  generalize enumerate xs T = ys
  induction ys with
  | nil => exact le_rfl
  | cons a ys ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Prod.fst_add]
    dsimp only at ih ⊢
    split <;> omega

theorem judge_small {H : ℕ} (get : Fin n → Fin n → ℚ × ℕ) (T : Finset (Fin n))
    (u k m j : ℕ) (hn : 2*n ≤ H) (hk : k+1 ≤ H) (hm : m ≤ H) :
    let xs := List.finRange n
    let ys := scoreTerms xs get T u k m j
    ys.length ≤ H ∧ ∀ x ∈ ys, Ratio.Small H x := by
  intro xs ys
  have len : xs.length = n := List.length_finRange
  have size : (enumerate xs T).length ≤ xs.length := List.length_filter_le _ _
  constructor
  · simp only [ys,scoreTerms,List.length_append,List.length_map]
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨by omega,(judge_count xs get T u _ i).trans (by omega),
        (judge_count xs get T u _ i).trans (by omega)⟩
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact ⟨Nat.zero_le _,(Nat.le_succ k).trans hk,hm⟩

#print axioms judge_score
#print axioms judge_count
#print axioms judge_small
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
