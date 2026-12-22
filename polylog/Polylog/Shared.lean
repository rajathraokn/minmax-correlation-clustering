import Polylog.Base

/-! A single shared trial. Only an old near-pair mask appears in the
constraints. The auxiliary metric queries never enter this mask. -/
namespace Polylog.Shared
open Finset
variable {V : Type}
abbrev Matrix (V : Type) := V → V → ℚ

def fee (E a t : ℚ) := if a ≤ 2*E then max (t-3*E) 0 else 0
def row (Y : Finset V) (E : ℚ) (d₀ t : Matrix V) (u : V) :=
  ∑ v ∈ Y, fee E (d₀ u v) (t u v)
def Trial (Y : Finset V) (E b : ℚ) (d₀ t : Matrix V) :=
  ∑ u ∈ Y, row Y E d₀ t u ≤ b^2*E/100
def marks (Y : Finset V) (E b : ℚ) (d₀ t : Matrix V) :=
  Y.filter fun u => b*E < row Y E d₀ t u

theorem fee_nn (E a t) : 0 ≤ fee E a t := by
  unfold fee
  split
  · exact le_max_right ..
  · exact le_rfl

theorem fee_bound {E : ℚ} (he : 0 < E) (x y : ℚ) :
    E*fee E x y ≤ (y-x)^2 := by
  unfold fee
  split
  next hx =>
    rcases le_total (y-3*E) 0 with l|l
    · rw [max_eq_right l,mul_zero]
      exact sq_nonneg _
    · rw [max_eq_left l]
      linarith only [sq_nonneg (y-x-E),mul_nonneg he.le (sub_nonneg.mpr hx),
        mul_nonneg he.le l,sq_nonneg E]
  next => rw [mul_zero]; exact sq_nonneg _

variable {Y Q : Finset V} {E b : ℚ} {d₀ d t : Matrix V}

theorem old_trial (he : 0 < E)
    (close : ∑ u ∈ Y, ∑ v ∈ Y, (d u v-d₀ u v)^2 ≤ b^2*E^2/100) :
    Trial Y E b d₀ d := by
  unfold Trial row
  apply (mul_le_mul_iff_right₀ he).mp
  simp only [mul_sum]
  exact (sum_le_sum fun u _ => sum_le_sum fun v _ => fee_bound he (d₀ u v) (d u v)).trans
    (close.trans_eq (by ring))

theorem few (he : 0 < E) (hb : 0 < b) (ok : Trial Y E b d₀ t) :
    100*((marks Y E b d₀ t).card:ℚ) ≤ b := by
  let M := marks Y E b d₀ t
  have a : (M.card:ℚ)*(b*E) ≤ b^2*E/100 := by
    rw [← nsmul_eq_mul,← sum_const]
    have sub : M ⊆ Y := filter_subset ..
    refine (sum_le_sum (g := row Y E d₀ t) fun u hu => (mem_filter.mp hu).2.le).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      sum_nonneg fun _ _ => fee_nn ..).trans ok
  apply (mul_le_mul_iff_left₀ (mul_pos hb he)).mp
  change 100*(M.card:ℚ)*(b*E) ≤ b*(b*E)
  linarith only [a]

theorem near {u : V} (hu : u ∈ Y) (good : u ∉ marks Y E b d₀ t)
    (sub : Q ⊆ Y) (big : b ≤ Q.card) (he : 0 < E)
    (close : ∀ v ∈ Q, d₀ u v ≤ 2*E) :
    ∑ v ∈ Q, t u v ≤ Q.card*(4*E) := by
  have small : row Y E d₀ t u ≤ b*E :=
    not_lt.mp (fun h => good (mem_filter.mpr ⟨hu,h⟩))
  have a : (∑ v ∈ Q, (t u v-3*E)) ≤ b*E := by
    refine le_trans (sum_le_sum fun v hv => ?_) (le_trans
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => fee_nn ..) small)
    rw [fee,ite_eq_left (close v hv)]
    exact le_max_left ..
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at a
  linarith only [a,mul_le_mul_of_nonneg_right big he.le]

/-- Every query uses the same t and the same set of marks. -/
theorem query {u : V} (hu : u ∈ Y) (good : u ∉ marks Y E b d₀ t)
    (sub : Q ⊆ Y) (big : b ≤ Q.card) (hb : 0 < b) (he : 0 < E)
    (close : ∀ v ∈ Q, d₀ u v ≤ 2*E)
    (e : Matrix V) (link : ∀ v ∈ Q, (128*E)*e u v ≤ t u v) :
    (∑ v ∈ Q, e u v) / Q.card ≤ 1/32 := by
  have a := (sum_le_sum link).trans (near hu good sub big he close)
  rw [← mul_sum] at a
  apply (div_le_iff₀ (hb.trans_le big)).mpr
  apply (mul_le_mul_iff_right₀ he).mp
  linarith only [a]

end Polylog.Shared

