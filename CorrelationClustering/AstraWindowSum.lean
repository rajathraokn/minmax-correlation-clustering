import CorrelationClustering.AstraRadialPrice

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- Charge every tick even when search exits early, then the selected window. -/
def windows (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q m : ℕ) :=
  let j := (search xs d U T L p q m).1.1.getD 0
  (∑ i ∈ Finset.range m, ((midpoint m i).2+(neighbors (midpoint m i).1).2)) + (neighbors j).2

theorem windows_le (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q m : ℕ)
    {H : ℕ} (size : 4*m+1 ≤ H) : windows xs d U T L p q m ≤ (m+1)*(16*H) := by
  have t := search_le xs d U T L p q m
  rw [Nat.succ_mul m]
  apply Nat.add_le_add _ (end_cost _ ((Nat.succ_le_succ t).trans size)).1
  apply le_trans (Finset.sum_le_sum (g := fun _ => 16*H)
    (fun i hi => (window_cost m i size (Finset.mem_range.mp hi)).2))
  simp

def passesCost (xs : List V) (d : V → V → ℚ) (U : Finset V) (L k : ℕ) :
    ℕ → Finset V → ℕ
  | 0, _ => 0
  | j+1, T =>
    let p := partition xs d (enumerate xs U) T (2*k) L 1 2
    windows xs d (enumerate xs U).toFinset T L 1 2 (2*k) +
      passesCost xs d U L k j (T \ p.1.1.2)

theorem passesCost_le (xs : List V) (d : V → V → ℚ) (U : Finset V) (L k j : ℕ)
    (T : Finset V) {H : ℕ} (size : 8*k+1 ≤ H) :
    passesCost xs d U L k j T ≤ j*(2*k+1)*(16*H) := by
  induction j generalizing T with
  | zero => simp [passesCost]
  | succ j ih =>
    rw [passesCost,Nat.succ_mul j,add_mul,add_comm]
    exact Nat.add_le_add (ih _) (windows_le _ _ _ _ _ _ _ _ (by omega))

#print axioms windows_le
#print axioms passesCost_le
end CorrelationClustering.Astra.Exec.Bits.Radial
