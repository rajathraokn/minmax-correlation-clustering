import CorrelationClustering.AstraDeviceHarvestGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem cull_prefix (read : Query (Fin n)) (U T : Finset (Fin n)) (k L j : ℕ)
    (acc : List Tape) (h : ∀ t ∈ acc, t.length = n) :
    let a := harvestRounds k L (packedMask U) (stretchRows (denseRows read)) j (packedMask T,acc)
    a.1.length = n ∧ a.2.length ≤ acc.length + j*n ∧ ∀ t ∈ a.2, t.length = n := by
  induction j generalizing T acc with
  | zero => simpa [harvestRounds,packedMask] using h
  | succ j ih =>
    rw [harvestRounds,harvest_round]
    let vs := List.finRange n
    let ps := sweepPass (meterMatrix vs read).1 U T (2*k) L 1 2
    let ms := (jobs vs U [viewPass ps]).map packedMask
    have hm : ms.length ≤ n := by
      simp only [ms,jobs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
      exact (List.length_filter_le _ _).trans List.length_finRange.le
    have ok : ∀ t ∈ acc ++ ms, t.length = n := by
      intro t ht
      rcases List.mem_append.mp ht with a|b
      · exact h t a
      · obtain ⟨P,_,rfl⟩ := List.mem_map.mp b
        simp [packedMask]
    obtain ⟨a,b,c⟩ := ih (T \ ps.2) (acc ++ ms) ok
    refine ⟨a,?_,c⟩
    exact b.trans (by rw [List.length_append,Nat.succ_mul]; omega)

theorem cull_cap {j c : ℕ} (hj : j ≤ c) (hn : n ≤ c) :
    2*(4*n)+1+j*n*(2*(4*n)+2) ≤ 24*(c+1)^3 := by
  calc
    _ ≤ 2*(4*c)+1+c*c*(2*(4*c)+2) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (c^3),Nat.zero_le (c^2)]

#print axioms cull_prefix
#print axioms cull_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
