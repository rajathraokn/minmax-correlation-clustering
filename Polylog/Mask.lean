import Polylog.Average
import Polylog.Systems

namespace Polylog.Shared
open Finset
variable {V : Type} {G : Graph V} {B : ℚ} {Y Q : Finset V}
    {d₀ t e : Matrix V} {E b : ℚ}

/-- One triangle via a random anchor point covers the whole mask. -/
theorem mask (metric : Basic G B Y 1 d₀) {u : V} (hu : u ∈ Y)
    (sub : Q ⊆ Y) (ne : Q.Nonempty)
    (small : ∀ a ∈ Q, ∀ v ∈ Q, d₀ a v ≤ E)
    (nearby : (∑ a ∈ Q, d₀ u a) / Q.card ≤ E) :
    ∀ v ∈ Q, d₀ u v ≤ 2*E := by
  intro v hv
  have pq : (0:ℚ) < Q.card := by exact_mod_cast ne.card_pos
  have h : (∑ _a ∈ Q, d₀ u v) ≤ ∑ a ∈ Q, (d₀ u a+E) := by
    refine sum_le_sum fun a ha => ?_
    have tri := metric.2.2.2.2.1 u hu a (sub ha) v (sub hv)
    linarith only [tri,small a ha v hv]
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  apply (mul_le_mul_iff_right₀ pq).mp
  linarith only [h,(div_le_iff₀ pq).mp nearby]

theorem unmarked {u : V} (metric : Basic G B Y 1 d₀) (hu : u ∈ Y)
    (good : u ∉ marks Y E b d₀ t) (sub : Q ⊆ Y) (big : b ≤ Q.card)
    (hb : 0 < b) (he : 0 < E)
    (small : ∀ a ∈ Q, ∀ v ∈ Q, d₀ a v ≤ E)
    (nearby : (∑ a ∈ Q, d₀ u a) / Q.card ≤ E)
    (link : ∀ v ∈ Q, (128*E)*e u v ≤ t u v) :
    (∑ v ∈ Q, e u v) / Q.card ≤ 1/32 := by
  have ne : Q.Nonempty := card_pos.mp (by exact_mod_cast hb.trans_le big)
  exact query hu good sub big hb he (mask metric hu sub ne small nearby) e link

end Polylog.Shared
