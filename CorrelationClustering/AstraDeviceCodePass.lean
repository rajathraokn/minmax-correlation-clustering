import CorrelationClustering.AstraDeviceCodeRow

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem code_bill (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (i j : Fin n → ℕ)
    (bound : ∀ c, j c ≤ activeTime p U tab i + 5*i c + 3*(126*(n+2)^3)) :
    (∑ c, sealTime p U tab c (j c)) ≤ (5*n+16)*(5*(∑ c, i c)+passBudget n) := by
  have localBound (c : Fin n) : sealTime p U tab c (j c) ≤
      5*activeTime p U tab i + 5*(5*i c)+16*(126*(n+2)^3) := by
    have := seal_time p U tab c (j c)
    have := bound c
    omega
  apply (pass_sum (fun c => 5*i c) _ _ _ localBound).trans
  rw [← Finset.mul_sum]
  have h := Nat.mul_le_mul_left n (active_time p U tab len i)
  nlinarith [Nat.zero_le (∑ c, i c)]

#print axioms code_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def codeSlice (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n) (j : Fin n → ℕ) :=
  ∑ c, sealTime p U tab c (j c)

/-- Each centre rebuilds the active table. The factor 5*n+16 pays for
those repetitions, clearing the scratch table and writing the option tag. -/
theorem code_pass (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (i : Fin n → ℕ) (h : ∀ c, RecordTrace p U c tab (i c)) :
    ∃ j : Fin n → ℕ, (∀ c, SealedTrace p U c tab (j c)) ∧
      Written (codeFeed (fun c => stageFeed p U c tab) (List.finRange n))
        ((List.finRange n).map (retainedMark p U tab)) (codeSlice p U tab j) ∧
      codeSlice p U tab j ≤ (5*n+16)*(5*(∑ c, i c)+passBudget n) := by
  have one (c : Fin n) : ∃ k ≤ activeTime p U tab i + 5*i c + 3*(126*(n+2)^3),
      SealedTrace p U c tab k := by
    obtain ⟨j,b,g⟩ := active_cell_bound p U c tab len i h
    obtain ⟨k,d,r⟩ := seal_call g
    exact ⟨k,by omega,r⟩
  choose j bound run using one
  exact ⟨j,run,mark_output p U tab j run,code_bill p U tab len i j bound⟩

#print axioms code_pass
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem code_sum (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (i j : GridPass n → Fin n → ℕ)
    (h : ∀ p ∈ ps, codeSlice p U tab (j p) ≤ (5*n+16)*(5*(∑ c, i p c)+passBudget n)) :
    (∑ c, (ps.map fun p => sealTime p U tab c (j p c)).sum) ≤
      (5*n+16)*(5*(ps.map fun p => ∑ c, i p c).sum + passBudget n * ps.length) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have a := h p List.mem_cons_self
    have b := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    unfold codeSlice at a
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,List.length_cons,Nat.mul_succ]
    apply (Nat.add_le_add a b).trans
    exact le_of_eq (by ring)

#print axioms code_sum
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
