import CorrelationClustering.AstraWitness

namespace CorrelationClustering.Astra.LP
variable {ι X : Type*} [Fintype ι]

/-- With m slacks, one of m+1 consecutive disjoint bands is empty.
Negative slacks count as near-tight for every positive threshold. -/
theorem slack_gap (s : ι → ℚ) (K δ : ℚ) (hk : 1 ≤ K) (hd : 0 < δ) :
    ∃ j ≤ Fintype.card ι, ∀ i, s i ≤ δ*K^j ∨ δ*K^(j+1) < s i := by
  by_contra! bad
  have pick (j : Fin (Fintype.card ι + 1)) :
      ∃ i, δ*K^j.val < s i ∧ s i ≤ δ*K^(j.val+1) := bad j.val (by omega)
  choose f hf using pick
  have diff (a b : Fin (Fintype.card ι + 1)) (h : a.val < b.val) : f a ≠ f b := by
    have le : δ*K^(a.val+1) ≤ δ*K^b.val :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk h) hd.le
    intro eq
    exact not_le_of_gt (hf b).1 (by rw [← eq]; exact (hf a).2.trans le)
  have inj : Function.Injective f := by
    intro a b eq
    apply Fin.ext
    exact le_antisymm (le_of_not_gt (fun h => diff b a h eq.symm))
      (le_of_not_gt (fun h => diff a b h eq))
  have impossible := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at impossible
  omega

/-- A sufficient local correction property for exact feasibility. Given
a point violating each inequality by at most δ, impose equality only on
rows with slack at most t. A correction that changes every slack by at
most K*t then preserves all rows outside the empty band. -/
theorem repair_slacks (s : ι → X → ℚ) (x : X) (K δ : ℚ)
    (hk : 1 ≤ K) (hd : 0 < δ) (weak : ∀ i, -δ ≤ s i x)
    (correct : ∀ t : ℚ, δ ≤ t → t ≤ δ*K^Fintype.card ι →
      ∃ y : X, (∀ i, |s i x| ≤ t → s i y = 0) ∧
        ∀ i, |s i y - s i x| ≤ K*t) :
    ∃ y : X, ∀ i, 0 ≤ s i y := by
  obtain ⟨j,hj,gap⟩ := slack_gap (fun i => s i x) K δ hk hd
  have low : δ ≤ δ*K^j := le_mul_of_one_le_right hd.le (one_le_pow₀ hk)
  obtain ⟨y,fix,move⟩ := correct _ low
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hj) hd.le)
  refine ⟨y,fun i => ?_⟩
  rcases gap i with near|far
  · exact (fix i (abs_le.mpr ⟨(neg_le_neg low).trans (weak i),near⟩)).ge
  · rw [pow_succ] at far
    linarith [(abs_le.mp (move i)).1]

/-- If the residuals on the selected rows lie on a rational grid of
spacing at least ρ, a sufficiently accurate correction forces them to
vanish. The grid need only apply to those rows, not to the whole point. -/
theorem grid_repair (s : ι → X → ℚ) (x : X) (K δ ρ : ℚ)
    (hk : 1 ≤ K) (hd : 0 < δ) (weak : ∀ i, -δ ≤ s i x)
    (precise : (K+1)*(δ*K^Fintype.card ι) < ρ)
    (project : ∀ t : ℚ, δ ≤ t → t ≤ δ*K^Fintype.card ι →
      ∃ y : X, (∀ i, |s i x| ≤ t → s i y ≠ 0 → ρ ≤ |s i y|) ∧
        ∀ i, |s i y - s i x| ≤ K*t) :
    ∃ y : X, ∀ i, 0 ≤ s i y := by
  apply repair_slacks s x K δ hk hd weak
  intro t lo hi
  obtain ⟨y,sep,move⟩ := project t lo hi
  refine ⟨y,?_,move⟩
  intro i near
  by_contra nz
  have far := sep i near nz
  have small : (K+1)*t < ρ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (by linarith)) precise
  have tri := abs_add_le (s i y - s i x) (s i x)
  rw [sub_add_cancel] at tri
  linarith [move i]

#print axioms grid_repair
#print axioms slack_gap
#print axioms repair_slacks
end CorrelationClustering.Astra.LP
