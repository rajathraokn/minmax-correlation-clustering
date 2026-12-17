import CorrelationClustering.AstraMoments
import CorrelationClustering.Objective

namespace CorrelationClustering.Astra
variable {V : Type*} [DecidableEq V]
open scoped Classical

/-- At the top level, linear bounds on uncut negative edges and the
upper bound on distances are needed in addition to the positive budgets. -/
structure Relaxation (G : SignedGraph V) (J : Moments V) (B r : ℕ) : Prop where
  valid : Valid J G.pos B r
  upper : ∀ x y, (J []).sep x y ≤ 1
  negative : ∀ x, ∑ y ∈ G.neg x, (1 - (J []).sep x y) ≤ B

omit [DecidableEq V] in
def occurs (q : V → V) (h : History V) : Prop :=
  ∀ e ∈ h, Sym2.lift (β := Prop) ⟨fun x y => q x ≠ q y,
    fun _ _ => propext ne_comm⟩ e

/-- Integral witness for every depth. Entries are zero or one, with a
history interpreted as the conjunction of its pair separations. -/
noncomputable def integral (q : V → V) : Moments V := fun h =>
  { S := fun a b c d => if occurs q h ∧ q a ≠ q b ∧ q c ≠ q d then 1 else 0
    nonneg := by intros; split <;> norm_num
    swap := by intros; simp only [and_left_comm,and_comm,and_assoc]
    symm := by intro a b c d; simp only [ne_comm]
    self_zero := by intros; simp
    tri := by
      intro a b c x y
      by_cases ab : q a = q b
      · simp [ab]
      by_cases bc : q b = q c
      · simp [← bc]
      by_cases ac : q a = q c <;> simp [ab,bc,ac] <;> split_ifs <;> norm_num
    le_sep := by
      intro a b c d
      by_cases h : q c = q d <;> simp [h]
      split <;> norm_num }

theorem integral_sep (q : V → V) (h : History V) (x y : V) :
    (integral q h).sep x y = if occurs q h ∧ q x ≠ q y then 1 else 0 := by
  simp [integral,JointSep.sep]

theorem integral_feasible (G : SignedGraph V) (q : V → V) (B r : ℕ)
    (ok : G.Budget q B) : Relaxation G (integral q) B r := by
  have pos (x : V) : ∑ y ∈ G.pos x, (if q x ≠ q y then (1 : ℝ) else 0) ≤ B := by
    rw [Finset.sum_boole]
    simpa only [SignedGraph.posErr,ne_comm] using
      (show ((G.posErr q x).card : ℝ) ≤ B by exact_mod_cast G.budget_pos ok x)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x
    simpa [integral_sep,occurs] using pos x
  · intro h _ a b x y
    rw [integral_sep]
    simp [integral,occurs,Sym2.lift_mk,and_comm,and_left_comm,and_assoc]
  · intro h _ a b x
    rw [integral_sep]
    by_cases hit : occurs q h ∧ q a ≠ q b
    · simpa [integral,hit.1,hit.2] using pos x
    · by_cases yes : occurs q h
      · have e : q a = q b := by_contra fun ne => hit ⟨yes,ne⟩
        simp [integral,e]
      · simp [integral,yes]
  · intro x y
    rw [integral_sep]; split <;> norm_num
  · intro x
    have e (y : V) : 1 - (integral q []).sep x y = if q y = q x then 1 else 0 := by
      by_cases same : q x = q y <;> simp [integral_sep,occurs,same,eq_comm]
    simp_rw [e]
    rw [Finset.sum_boole]
    exact_mod_cast G.budget_neg ok x

/-- The strict top-level diameter bound pays at most twice the budget
for negative errors. The positive loss is charged separately. -/
theorem signed_loss [Fintype V] {G : SignedGraph V} {J : Moments V} {B r : ℕ}
    (ok : Relaxation G J B r) (g : V → V) (L : ℕ)
    (diam : ∀ x y, g x = g y → (J []).sep x y < 1 / 2)
    (pos : ∀ x, (G.posErr g x).card ≤ L) : G.maxCost g ≤ L + 2 * B := by
  apply (G.maxCost_le_iff g _).mpr
  intro x
  apply Nat.add_le_add (pos x)
  have bound : ((G.negErr g x).card : ℝ) * (1/2) ≤ B := calc
    _ = ∑ _y ∈ G.negErr g x, (1/2 : ℝ) := by simp
    _ ≤ ∑ y ∈ G.negErr g x, (1 - (J []).sep x y) := by
      apply Finset.sum_le_sum
      intro y hy
      linarith [diam x y (Finset.mem_filter.mp hy).2.symm]
    _ ≤ ∑ y ∈ G.neg x, (1 - (J []).sep x y) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun y _ _ => sub_nonneg.mpr (ok.upper x y))
    _ ≤ B := ok.negative x
  exact_mod_cast (show ((G.negErr g x).card : ℝ) ≤ 2 * B by linarith)

#print axioms integral_feasible
#print axioms signed_loss
end CorrelationClustering.Astra
