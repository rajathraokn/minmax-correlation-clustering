import Polylog.Base

/-! Replace every quantile constraint by one sum of positive parts.
The maximizing subset is the set of positive terms, even on a short list. -/
namespace Polylog.Hinge
open Finset
variable {V : Type} (S : Finset V) (E : ℚ) (y : V → ℚ)

def active := S.filter fun v => 2*E < y v
def excess := ∑ v ∈ S, max (y v-2*E) 0
def slack (b : ℕ) := (b:ℚ)*E - ∑ v ∈ S, (y v-2*E)

theorem realizes : excess S E y = ∑ v ∈ active S E y, (y v-2*E) := by
  rw [active,sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split
  next h => exact max_eq_left (sub_nonneg.mpr h.le)
  next h => exact max_eq_right (sub_nonpos.mpr (not_lt.mp h))

variable {S E y} {T : Finset V} {x : V → ℚ} {b : ℕ}

theorem maximal (sub : T ⊆ S) :
    ∑ v ∈ T, (y v-2*E) ≤ excess S E y :=
  (sum_le_sum (s := T) (fun v _ => le_max_left (y v-2*E) 0)).trans
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_right _ _)

theorem feasible :
    excess S E y ≤ b*E ↔ ∀ T ⊆ S, 0 ≤ slack T E y b := by
  constructor
  · intro h T sub
    exact sub_nonneg.mpr ((maximal sub).trans h)
  · intro h
    rw [realizes]
    exact sub_nonneg.mp (h _ (filter_subset _ _))

theorem dominated (le : ∀ v ∈ T, y v ≤ x v) :
    slack T E x b ≤ slack T E y b := by
  unfold slack
  exact sub_le_sub_left (sum_le_sum fun v hv => sub_le_sub (le v hv) le_rfl) _

theorem old_margin (pos : 0 < E) (hb : 0 < b) (base : ∀ v ∈ S, x v ≤ E)
    (motion : ∑ v ∈ S, (y v-x v)^2 ≤ E^2*b/4) (sub : T ⊆ S) :
    E/4 < slack T E y b := by
  have a : 4*E*(∑ v ∈ T, (y v-2*E)) ≤ E^2*b/4 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun v hv => ?_) (le_trans
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _) motion)
    linarith only [sq_nonneg (y v-x v-2*E),
      mul_nonneg pos.le (sub_nonneg.mpr (base v (sub hv)))]
  have big : (1:ℚ) ≤ b := by exact_mod_cast hb
  unfold slack
  apply (mul_lt_mul_iff_right₀ pos).mp
  linarith only [a,mul_le_mul_of_nonneg_left big (sq_nonneg E),sq_pos_of_pos pos]

/-- At success use the minimum mass and normalize.
Each marked vertex costs at least twice the allowed per-vertex average. -/
theorem marks {r : ℚ} (pr : 0 < r) (hb : 0 < b)
    (ok : excess S (r/4096) (fun v => r/32*y v) ≤ b*(r/4096)) :
    (S.filter fun v => 1/32 < y v).card < b := by
  let T := S.filter fun v => 1/32 < y v
  have a : (T.card:ℚ)*(r/2048) ≤ b*(r/4096) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum fun v hv => ?_)
      ((maximal (filter_subset _ _)).trans ok)
    linarith only [mul_lt_mul_of_pos_left (mem_filter.mp hv).2 pr]
  have pb : (0:ℚ) < b := by exact_mod_cast hb
  have lt : (T.card:ℚ) < b := by
    apply (mul_lt_mul_iff_left₀ pr).mp
    linarith only [a,mul_pos pb pr]
  exact_mod_cast lt

/-- On success decrease all masses to their common lower bound.
The predicate P contains the constraints on normalized coordinates. -/
theorem fixed_mass (lo : ℚ) (P : (V → ℚ) → Prop) (t : V → ℚ)
    (nn : ∀ v ∈ S, 0 ≤ y v) :
    (∃ m, lo ≤ m ∧ P y ∧ (∀ v ∈ S, m*y v ≤ t v) ∧
      excess S E (fun v => m*y v) ≤ b*E) ↔
    P y ∧ (∀ v ∈ S, lo*y v ≤ t v) ∧ excess S E (fun v => lo*y v) ≤ b*E := by
  constructor
  · rintro ⟨m,le,hp,ht,he⟩
    have mono (v) (hv : v ∈ S) := mul_le_mul_of_nonneg_right le (nn v hv)
    exact ⟨hp,fun v hv => (mono v hv).trans (ht v hv),
      le_trans (sum_le_sum (fun v hv => max_le_max (sub_le_sub (mono v hv) le_rfl) le_rfl)) he⟩
  · exact fun ⟨hp,ht,he⟩ => ⟨lo,le_rfl,hp,ht,he⟩

end Polylog.Hinge

