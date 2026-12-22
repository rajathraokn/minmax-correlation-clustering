import Polylog.Epoch
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Polylog.Motion
open Finset
variable {V A : Type}

/-- The columns can be the entire supplying metric, even when just a
subset of its rows is tracked. Each row uses its own witness time. -/
theorem witnesses (T : Finset V) (B : Finset A) (M : Finset V) (sub : M ⊆ T)
    (f : ℕ → V × A → ℚ) (c : ℕ → ℚ) (N L : ℕ) (η Δ z : ℚ)
    (en : 0 ≤ η) (size : T.card ≤ 2^L)
    (clock : ∀ i j, i ≤ j → j ≤ N →
       energy (T ×ˢ B) f i (fun _ => j) ≤ c j-c i + η)
    (span : ∀ i ≤ N, c i - c 0 ≤ Δ)
    (moved : ∀ v ∈ M, ∃ t ≤ N, z ≤ ∑ a ∈ B, (f t (v,a)-f 0 (v,a))^2) :
    M.card*z ≤ ((L:ℚ)+1)^2 * (Δ + 2^L*η) := by
  classical
  let t (v : V) := if h : v ∈ M then (moved v h).choose else 0
  have bound (v) : t v ≤ N := by
    by_cases h : v ∈ M
    · simp only [t,dite_eq_left h]
      exact (moved v h).choose_spec.1
    · simp [t,h]
  let g (x : V × A) := t x.1
  have le : (T ×ˢ B).image g ⊆ T.image t := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem t (mem_product.mp hp).1
  refine le_trans ?_ (compressed _ f c N L η Δ en clock span g (fun x _ => bound x.1)
    ((card_le_card le).trans (card_image_le.trans size)))
  rw [energy,sum_product,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  refine sum_le_sum fun v hv => ?_
  simp only [g,t,dite_eq_left hv]
  exact (moved v hv).choose_spec.2

def allowance (b z L : ℚ) := b^2*z^2/(10^10*L^2)

theorem sparse {L b : ℕ} {z η : ℚ} (hl : 0 < L) (hb : 0 < b) (hz : 0 < z)
    (small : 2^L*η ≤ allowance b z L)
    {m : ℕ} (e : m*(b*z^2/10000) ≤
      ((L:ℚ)+1)^2 * (allowance b z L + 2^L*η)) :
    100*m < b := by
  have pl : (1:ℚ) ≤ L := by exact_mod_cast hl
  have pb : (0:ℚ) < b := by exact_mod_cast hb
  have a : 0 < allowance b z L := by unfold allowance; positivity
  have cap : (m:ℚ)*(b*z^2/10000) ≤
      (2*(L:ℚ))^2*(2*allowance b z L) := by
    refine le_trans e (le_trans (mul_le_mul_of_nonneg_left (show
        allowance b z L + 2^L*η ≤ 2*allowance b z L by linarith)
        (sq_nonneg _)) ?_)
    gcongr
    linarith
  rw [show (2*(L:ℚ))^2*(2*allowance b z L) =
    (b:ℚ)^2*z^2/1250000000 by unfold allowance; field_simp; ring] at cap
  have lt : 100*(m:ℚ) < b := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (b:ℚ)*z^2 by positivity)).mp
    linarith only [cap,show 0 < (b:ℚ)^2*z^2 by positivity]
  exact_mod_cast lt

end Polylog.Motion

