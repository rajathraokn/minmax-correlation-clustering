import CorrelationClustering.AstraGrid
import CorrelationClustering.AstraExtend

namespace CorrelationClustering.Astra.Grid
variable {V : Type*} [DecidableEq V]

/-- Every round uses all centers. Only the remaining test set shrinks. -/
def cover (d : V → V → ℚ) (points : List V) (m : ℕ) (D t : ℚ) :
    ℕ → Finset V → List ((V → Option V) × Finset V)
  | 0, _ => []
  | k+1, T =>
    let out := partition d points T m D t (1/2)
    out :: cover d points m D t k (T \ out.2)

/-- The residual returned by the outer grid and the labels to reuse
when reattaching it. -/
def outer (d : V → V → ℚ) (points : List V) (k : ℕ) (D μ : ℚ) :=
  let m := ⌊D / (32*μ)⌋₊
  let out := partition d points points.toFinset m (8*m*μ) μ (k/m)
  (out.1, points.toFinset \ out.2)

variable [PseudoMetricSpace V] {d : V → V → ℚ}

theorem cover_spec (agree : ∀ a b, (d a b : ℝ) = dist a b)
    (points : List V) (m : ℕ) (hm : 0 < m) (D t : ℚ) (ht : 0 < t) (scale : D = 8*m*t)
    (size : Real.log points.toFinset.card ≤ (m : ℝ) / 2)
    (k : ℕ) (T : Finset V) (sub : T ⊆ points.toFinset) (enough : T.card < 2 ^ k) :
    let parts := cover d points m D t k T
    parts.length = k ∧
    (∀ p ∈ parts, p.2 ⊆ T ∧
      (∀ a ∈ points, ∀ b ∈ points, p.1 a = p.1 b → dist a b ≤ D) ∧
      ∀ a ∈ p.2, ∀ b, dist a b ≤ t → p.1 a = p.1 b) ∧
    (∀ a ∈ T, ∃ p ∈ parts, a ∈ p.2) := by
  induction k generalizing T with
  | zero =>
    have e : T = ∅ := Finset.card_eq_zero.mp (by simpa using enough)
    simp [cover,e]
  | succ k ih =>
    let p := partition d points T m D t (1/2)
    obtain ⟨hit,bound,diam,pad⟩ :=
      partition_spec agree points T sub m hm D t (1/2) ht scale (by push_cast; linarith)
    have half : 2 * (T \ p.2).card ≤ T.card := by
      change ((T \ p.2).card : ℝ) ≤ _ at bound
      push_cast at bound
      exact_mod_cast (show (2 : ℝ) * (T \ p.2).card ≤ T.card by linarith)
    rw [pow_succ] at enough
    obtain ⟨len,good,covered⟩ := ih (T \ p.2) (Finset.sdiff_subset.trans sub) (by omega)
    rw [cover]
    refine ⟨congrArg Nat.succ len,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | old
      · exact ⟨hit,diam,pad⟩
      exact ⟨(good q old).1.trans Finset.sdiff_subset,(good q old).2⟩
    intro a ha
    by_cases h : a ∈ p.2
    · exact ⟨p,List.mem_cons_self,h⟩
    obtain ⟨q,hq,mem⟩ := covered a (Finset.mem_sdiff.mpr ⟨ha,h⟩)
    exact ⟨q,List.mem_cons_of_mem _ hq,mem⟩

theorem outer_spec (agree : ∀ a b, (d a b : ℝ) = dist a b) (points : List V)
    (k : ℕ) (D μ : ℚ) (hμ : 0 < μ) (room : 128*μ ≤ D)
    (size : Real.log points.toFinset.card ≤ k) :
    let out := outer d points k D μ
    out.2 ⊆ points.toFinset ∧
    (out.2.card : ℝ) ≤ 64 * k * (μ : ℝ) * points.toFinset.card / D ∧
    (∀ a ∈ points, ∀ b ∈ points, out.1 a = out.1 b → dist a b ≤ (D : ℝ)/4) ∧
    (∀ a ∈ points, a ∉ out.2 → ∀ b, dist a b ≤ μ → out.1 a = out.1 b) := by
  let m := ⌊D / (32*μ)⌋₊
  have hd : 0 < D := by linarith
  have den : 0 < 32*μ := by positivity
  have hm : 0 < m := Nat.floor_pos.mpr ((le_div_iff₀ den).mpr (by linarith))
  have up : (m : ℚ) * (32*μ) ≤ D := (le_div_iff₀ den).mp (Nat.floor_le (by positivity))
  have lo : D ≤ (m : ℚ) * 64 * μ := by
    have h : D / (32*μ) < (m : ℚ) + 1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ den).mp h]
  have growth : Real.log points.toFinset.card ≤ (m : ℝ) * ((k / (m : ℚ) : ℚ) : ℝ) := by
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
    exact size
  obtain ⟨_,bound,diam,pad⟩ := partition_spec agree points points.toFinset
    (Finset.Subset.refl _) m hm _ μ (k/m) hμ rfl growth
  refine ⟨Finset.sdiff_subset,bound.trans ?_,?_,?_⟩
  · have low : (D : ℝ) ≤ (m : ℝ) * 64 * μ := by exact_mod_cast lo
    push_cast
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left low
      (show 0 ≤ (points.toFinset.card : ℝ) * k by positivity)]
  · intro a ha b hb e
    apply (diam a ha b hb e).trans
    exact_mod_cast (show (8 * m * μ : ℚ) ≤ D/4 by linarith)
  · intro a ha out
    exact pad a (by_contra fun h => out (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ha,h⟩))

#print axioms cover_spec
#print axioms outer_spec
end CorrelationClustering.Astra.Grid
