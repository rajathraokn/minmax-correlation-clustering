import CorrelationClustering.AstraPermutation
import CorrelationClustering.AstraPadding

/-! Composition of the center-order algorithm with finite-ball padding. -/
namespace CorrelationClustering.Astra
variable {V : Type*} [DecidableEq V]

private theorem zero_or_one (bad outer : Finset V) (cs : List V) :
    fails bad outer cs = 0 ∨ fails bad outer cs = 1 := by
  induction cs with
  | nil => simp [fails]
  | cons c cs ih =>
    by_cases h : c ∈ outer
    · by_cases hb : c ∈ bad <;> simp [fails, h, hb]
    · simpa [fails, h] using ih

private theorem count_pass (tests : Finset V) (bad outer : V → Finset V) (cs : List V) :
    ((tests.filter (fun v => fails (bad v) (outer v) cs = 0)).card : ℚ) +
      (∑ v ∈ tests, fails (bad v) (outer v) cs) = tests.card := by
    rw [← Finset.sum_boole, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _v ∈ tests, (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro v _
        rcases zero_or_one (bad v) (outer v) cs with h | h <;> simp [h]
      _ = _ := by simp

variable [PseudoMetricSpace V]

noncomputable def candidates (centers : Finset V) (r : ℝ) (v : V) :=
  centers.filter (fun c => dist c v ≤ r)

omit [DecidableEq V] in
theorem first_exists {v : V} {cs : List V} (hv : v ∈ cs) {r : ℝ} (hr : 0 ≤ r) :
    ∃ c, firstWithin r v cs = some c := by
  induction cs with
  | nil => simp at hv
  | cons c cs ih =>
    by_cases hit : dist c v ≤ r
    · exact ⟨c, by simp [firstWithin, firstCenter, hit]⟩
    · have ne : v ≠ c := by rintro rfl; simp [hr] at hit
      simpa [firstWithin, firstCenter, hit] using ih ((List.mem_cons.mp hv).resolve_left ne)

private theorem inner_of_pass {centers : Finset V} {cs : List V} {v c : V} {lo hi : ℝ}
    (inside : ∀ x ∈ cs, x ∈ centers)
    (winner : firstWithin hi v cs = some c)
    (pass : fails (candidates centers hi v \ candidates centers lo v)
      (candidates centers hi v) cs = 0) : dist c v ≤ lo := by
  induction cs with
  | nil => simp [firstWithin, firstCenter] at winner
  | cons x xs ih =>
    have hx := inside x (by simp)
    by_cases hit : dist x v ≤ hi
    · simp [firstWithin, firstCenter, hit] at winner
      subst x
      by_contra miss
      simp [fails, candidates, hx, hit, miss] at pass
    · apply ih (fun y hy => inside y (by simp [hy]))
      · simpa [firstWithin, firstCenter, hit] using winner
      · simpa [fails, candidates, hx, hit] using pass

omit [PseudoMetricSpace V] in
def buildOrder (points : List V) (tests : Finset V) (outer inner : V → Finset V) :=
  let bad := fun v => outer v \ inner v
  let cs := orderLoop bad outer points.length points tests
  (cs,tests.filter (fun v => fails (bad v) (outer v) cs = 0))

/-- Deterministic output at any radius that meets the average score target. -/
theorem padding_at (points : List V) (tests : Finset V) (sub : tests ⊆ points.toFinset)
    (r D t rate : ℝ) (hr : 0 ≤ r) (high : r ≤ D / 2) (ht : 0 < t)
    (avg : ∑ v ∈ tests, (1 - ballCount points.toFinset v (r-t) /
      ballCount points.toFinset v (r+t)) ≤ (tests.card : ℝ) * rate) :
    let out := buildOrder points tests (candidates points.toFinset (r+t)) (candidates points.toFinset (r-t))
    out.1.Perm points ∧ out.2 ⊆ tests ∧ ((tests \ out.2).card : ℝ) ≤ tests.card * rate ∧
      (∀ u ∈ points, ∀ w ∈ points, firstWithin r u out.1 = firstWithin r w out.1 → dist u w ≤ D) ∧
      (∀ v ∈ out.2, ∀ w, dist v w ≤ t → firstWithin r v out.1 = firstWithin r w out.1) := by
  let outer : V → Finset V := candidates points.toFinset (r+t)
  let inner := candidates points.toFinset (r-t)
  let bad := fun v => outer v \ inner v
  have nested (v) : inner v ⊆ outer v := by
    intro x hx
    obtain ⟨mem, hdist⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem, by linarith⟩
  have live (v) (hv : v ∈ tests) :
      bad v ⊆ outer v ∧ outer v ⊆ points.toFinset ∧ (outer v).Nonempty :=
    ⟨Finset.sdiff_subset, Finset.filter_subset _ _,
      v, Finset.mem_filter.mpr ⟨sub hv, by rw [dist_self]; linarith⟩⟩
  let cs := orderLoop bad outer points.length points tests
  have perm : cs.Perm points := orderLoop_perm _ _ _ _ _
  have bound := orderLoop_bound bad outer points.length points tests le_rfl live
  have count := count_pass tests bad outer cs
  let good := tests.filter (fun v => fails (bad v) (outer v) cs = 0)
  have subset : good ⊆ tests := Finset.filter_subset _ _
  refine ⟨perm, subset, ?_, ?_, ?_⟩
  · change ((tests \ good).card : ℝ) ≤ _
    rw [Finset.card_sdiff subset, Nat.cast_sub (Finset.card_le_card subset)]
    have eq : ∑ v ∈ tests, (bad v).card / ((outer v).card : ℚ) =
        ∑ v ∈ tests, (1 - (inner v).card / ((outer v).card : ℚ)) :=
      Finset.sum_congr rfl fun v hv => ring_ratio _ _ (nested v) (live v hv).2.2
    rw [eq] at bound
    have q : (tests.card : ℚ) - good.card ≤
        ∑ v ∈ tests, (1 - (inner v).card / ((outer v).card : ℚ)) := by
      change (good.card : ℚ) + (∑ v ∈ tests, fails (bad v) (outer v) cs) = _ at count
      rw [← count,add_sub_cancel_left]
      exact bound
    apply le_trans _ avg
    have h := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at h
    exact h
  · intro u hu w _ same
    obtain ⟨c,hc⟩ := first_exists (perm.mem_iff.mpr hu) hr
    exact (center_part_diameter hc (same.symm.trans hc)).trans (by linarith)
  · intro v hv w near
    obtain ⟨hv,pass⟩ := Finset.mem_filter.mp hv
    obtain ⟨c,win⟩ := first_exists (perm.mem_iff.mpr (List.mem_toFinset.mp (sub hv)))
      (add_nonneg hr ht.le)
    have hinner := inner_of_pass (fun x hx => List.mem_toFinset.mpr (perm.mem_iff.mp hx)) win pass
    exact (inner_winner_pads win hinner v (by simpa using ht.le)).trans
      (inner_winner_pads win hinner w near).symm

/-- A common radius and center order give diameter at most D on the input
vertices and contain the entire closed t-ball of all but a rate fraction of the tests. -/
theorem padding_bound (points : List V) (tests : Finset V) (sub : tests ⊆ points.toFinset)
    (m : ℕ) (hm : 0 < m) (D t : ℝ) (ht : 0 < t) (scale : D = 8 * m * t)
    (rate : ℝ) (size : Real.log points.toFinset.card ≤ (m : ℝ) * rate) :
    ∃ (r : ℝ) (cs : List V) (good : Finset V),
      cs.Perm points ∧ good ⊆ tests ∧ ((tests \ good).card : ℝ) ≤ tests.card * rate ∧
      (∀ u ∈ points, ∀ w ∈ points, firstWithin r u cs = firstWithin r w cs → dist u w ≤ D) ∧
      (∀ v ∈ good, ∀ w, dist v w ≤ t → firstWithin r v cs = firstWithin r w cs) := by
  obtain ⟨r, low, high, avg⟩ := exists_padding_radius _ _ sub m hm D t ht scale rate size
  have hr : 0 ≤ r := by
    have : 0 ≤ D := by rw [scale]; positivity
    linarith
  let out := buildOrder points tests (candidates points.toFinset (r+t)) (candidates points.toFinset (r-t))
  exact ⟨r,out.1,out.2,padding_at points tests sub r D t rate hr high ht avg⟩

/-- A common radius and center order give diameter at most D on the input
vertices and contain the entire closed t-ball of at least half the tests. -/
theorem half_padding (points : List V) (tests : Finset V) (sub : tests ⊆ points.toFinset)
    (m : ℕ) (hm : 0 < m) (D t : ℝ) (ht : 0 < t) (scale : D = 8 * m * t)
    (size : Real.log points.toFinset.card ≤ (m : ℝ) / 2) :
    ∃ (r : ℝ) (cs : List V) (good : Finset V),
      cs.Perm points ∧ good ⊆ tests ∧ tests.card ≤ 2 * good.card ∧
      (∀ u ∈ points, ∀ w ∈ points, firstWithin r u cs = firstWithin r w cs → dist u w ≤ D) ∧
      (∀ v ∈ good, ∀ w, dist v w ≤ t → firstWithin r v cs = firstWithin r w cs) := by
  obtain ⟨r,cs,good,perm,subset,bound,diam,pad⟩ :=
    padding_bound points tests sub m hm D t ht scale (1/2) (by linarith)
  refine ⟨r,cs,good,perm,subset,?_,diam,pad⟩
  rw [Finset.card_sdiff subset, Nat.cast_sub (Finset.card_le_card subset)] at bound
  exact_mod_cast (show (tests.card : ℝ) ≤ 2 * good.card by linarith)

#print axioms padding_bound
#print axioms half_padding
end CorrelationClustering.Astra
