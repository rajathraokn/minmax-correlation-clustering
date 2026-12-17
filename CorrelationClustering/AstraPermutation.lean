import CorrelationClustering.AstraOrder

namespace CorrelationClustering.Astra
variable {V T : Type*} [DecidableEq V]

/-- At each step we only carry forward tests whose outer ball is still untouched. -/
def orderLoop (bad outer : T → Finset V) : ℕ → List V → Finset T → List V
  | 0, rest, _ => rest
  | fuel + 1, rest, live =>
    match nextCenter rest live bad outer with
    | none => rest
    | some c => c :: orderLoop bad outer fuel (rest.erase c)
        (live.filter fun v => c ∉ outer v)

/-- Failure means the first center in the outer ball is in its bad ring. -/
def fails (bad outer : Finset V) : List V → ℚ
  | [] => 0
  | c :: cs => if c ∈ outer then (if c ∈ bad then 1 else 0) else fails bad outer cs

theorem orderLoop_perm (bad outer : T → Finset V) (fuel : ℕ) (rest : List V)
    (live : Finset T) : (orderLoop bad outer fuel rest live).Perm rest := by
  induction fuel generalizing rest live with
  | zero => simp [orderLoop]
  | succ fuel ih =>
    rw [orderLoop]
    split
    · exact List.Perm.refl _
    · rename_i c h
      have hc : c ∈ rest := List.mem_of_find?_eq_some h
      exact ((ih _ _).cons c).trans (List.perm_cons_erase hc).symm

theorem ring_ratio (I O : Finset V) (sub : I ⊆ O) (ho : O.Nonempty) :
    ((O \ I).card : ℚ) / O.card = 1 - (I.card : ℚ) / O.card := by
  rw [Finset.card_sdiff sub, Nat.cast_sub (Finset.card_le_card sub), sub_div, div_self]
  exact_mod_cast ho.card_pos.ne'

/-- The order produced by the scan fails no more tests than the initial score. -/
theorem orderLoop_bound (bad outer : T → Finset V) (fuel : ℕ) (rest : List V)
    (live : Finset T) (len : rest.length ≤ fuel)
    (h : ∀ v ∈ live, bad v ⊆ outer v ∧ outer v ⊆ rest.toFinset ∧ (outer v).Nonempty) :
    ∑ v ∈ live, fails (bad v) (outer v) (orderLoop bad outer fuel rest live) ≤
      ∑ v ∈ live, (bad v).card / ((outer v).card : ℚ) := by
  induction fuel generalizing rest live with
  | zero =>
    have hempty : rest = [] := by simpa using len
    subst rest
    simp [orderLoop, fails]
    apply Finset.sum_nonneg
    intro v _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | succ fuel ih =>
    by_cases hr : rest.toFinset.Nonempty
    · obtain ⟨c,hc,choice,step⟩ := nextCenter_spec rest live bad outer hr h
      let pending := live.filter (fun v => c ∉ outer v)
      have smaller : (rest.erase c).length ≤ fuel := by
        rw [List.length_erase_of_mem hc]
        omega
      have valid : ∀ v ∈ pending, bad v ⊆ outer v ∧ outer v ⊆ (rest.erase c).toFinset ∧
          (outer v).Nonempty := by
        intro v hv
        obtain ⟨hv, miss⟩ := Finset.mem_filter.mp hv
        obtain ⟨hb,ho,hne⟩ := h v hv
        refine ⟨hb, ?_, hne⟩
        intro x hx
        have ne : x ≠ c := fun eq => miss (eq ▸ hx)
        simpa [List.mem_erase_of_ne ne] using ho hx
      let tail := orderLoop bad outer fuel (rest.erase c) pending
      rw [orderLoop, choice]
      change ∑ v ∈ live, fails (bad v) (outer v) (c :: tail) ≤ _
      calc
        _ = ((live.filter (fun v => c ∈ bad v)).card : ℚ) +
            ∑ v ∈ pending, fails (bad v) (outer v) tail := by
          unfold pending
          rw [← Finset.sum_boole, Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v hv
          by_cases hit : c ∈ outer v
          · simp [fails, hit]
          · have safe : c ∉ bad v := fun hb => hit ((h v hv).1 hb)
            simp [fails, hit, safe]
        _ ≤ _ := by
          apply (add_le_add_left (ih _ _ smaller valid) _).trans
          unfold pending
          rw [reveal_accounting]
          exact add_le_of_nonpos_right step
    · have empty : live = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact hr ((h v hv).2.2.mono (h v hv).2.1)
      simp [empty]

#print axioms orderLoop_bound
#print axioms ring_ratio
#print axioms orderLoop_perm
end CorrelationClustering.Astra
