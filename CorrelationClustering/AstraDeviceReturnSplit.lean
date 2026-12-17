import CorrelationClustering.AstraDeviceReclaimRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def returnCost (T : ℕ) := 19*T+4

theorem return_cost {i T s j : ℕ} (a : i ≤ T) (b : s ≤ 9*T) (c : j ≤ 2*s+3) :
    i+1+j ≤ returnCost T := by
  unfold returnCost
  omega

#print axioms return_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def returnSplit (r : Bool) := seqTable (splitMachine r) reclaim (fun _ => .next)

def ReturnSplitBound (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) (labels : List (Fin n)) (K : ℕ) :=
  let r := decide (1 < Q.card)
  ∀ z : Tape,
    let start := decisionOut Q H U f b z (returned r g (List.finRange n) [])
    let T := returnCost (4*K+6*z.length)
    ∃ i ≤ T,
      Stops (returnSplit r) (.inl (.inl (.inl (.inl (.inl .start)))),start)
        (.inr .done,[],z,[],writtenIds labels []) i ∧
      ∀ j d, drive (returnSplit r) j (.inl (.inl (.inl (.inl (.inl .start)))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 5*T

theorem return_split (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) (labels : List (Fin n)) (K : ℕ)
    (len : labels.length = n) (h : SplitBound Q H U f b g labels K) :
    ReturnSplitBound Q H U f b g labels K := by
  unfold ReturnSplitBound
  intro r z start T
  obtain ⟨i,hi,run,space⟩ := h z
  let rows := splitRows r f b g
  have eq : rows.length = labels.length := by simp [rows,splitRows,len]
  have finish := seq_stops (p := splitMachine r) (q := reclaim) (fun _ => .next)
    run (reclaim_run rows labels z eq)
  have size := (space i _ run.1).2
  have cost : i+1+reclaimTime rows labels z ≤ T :=
    return_cost hi (size.trans (Nat.mul_le_mul_right _ (by decide))) (reclaim_time rows labels z)
  refine ⟨_,cost,finish,fun j d e => ?_⟩
  obtain ⟨le,peak⟩ := stops_space finish e
  have init : tapeSize ((),start) ≤ T := (space 0 _ rfl).2.trans (by unfold T returnCost; omega)
  exact ⟨le,peak.trans ((Nat.add_le_add init (Nat.mul_le_mul_left 4 cost)).trans (by omega))⟩

#print axioms return_split
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
