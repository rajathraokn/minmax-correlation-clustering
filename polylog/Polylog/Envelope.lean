import Polylog.Mix
import Mathlib.Data.Finset.Max

/-! No chosen optimizer for the shared metric. Reconstruct the
least majorant entry by entry, including for the empty family. -/
namespace Polylog.Shared
open Finset
variable {V J : Type} (I : Finset J) (a : ℚ) (e : J → Matrix V)

def envelope : Matrix V := fun u v =>
  (insert 0 (I.image fun i => a*e i u v)).max' (insert_nonempty ..)

theorem envelope_nn (u v) : 0 ≤ envelope I a e u v :=
  le_max' _ _ (mem_insert_self ..)

theorem envelope_ge {i : J} (hi : i ∈ I) (u v) : a*e i u v ≤ envelope I a e u v :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun j => a*e j u v) hi))

theorem envelope_le {u v : V} {z : ℚ} (hz : 0 ≤ z)
    (bound : ∀ i ∈ I, a*e i u v ≤ z) : envelope I a e u v ≤ z := by
  apply max'_le
  intro t ht
  rcases mem_insert.mp ht with rfl|h
  · exact hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact bound i hi

variable {I a e} {G : Graph V} {B : ℚ} {Y : Finset V}

theorem envelope_basic (ha : 0 ≤ a) (ok : ∀ i ∈ I, Basic G B Y 1 (e i))
    (cap : ∀ u v, envelope I a e u v ≤ 1) (pay : Positive G B Y 1 (envelope I a e)) :
    Basic G B Y 1 (envelope I a e) := by
  have sym (u) (hu : u ∈ Y) (v) (hv : v ∈ Y) : envelope I a e u v ≤ envelope I a e v u := by
    refine envelope_le I a e (envelope_nn ..) fun i hi => ?_
    rw [(ok i hi).2.2.2.1 u hu v hv]
    exact envelope_ge _ _ _ hi _ _
  refine ⟨le_of_lt zero_lt_one,fun u v => ⟨envelope_nn ..,cap u v⟩,?_,
    fun u hu v hv => le_antisymm (sym u hu v hv) (sym v hv u hu),?_,pay⟩
  · intro u hu
    apply le_antisymm _ (envelope_nn ..)
    apply envelope_le _ _ _ le_rfl
    intro i hi
    rw [(ok i hi).2.2.1 u hu,mul_zero]
  · intro u hu v hv w hw
    refine envelope_le _ _ _ (add_nonneg (envelope_nn ..) (envelope_nn ..)) fun i hi => ?_
    apply (mul_le_mul_of_nonneg_left ((ok i hi).2.2.2.2.1 u hu v hv w hw) ha).trans
    rw [mul_add]
    exact add_le_add (envelope_ge _ _ _ hi _ _) (envelope_ge _ _ _ hi _ _)

/-- A feasible epigraph variable can be forgotten. It need only
satisfy box, budget and mask inequalities, with no triangle rows. -/
theorem envelope_from_slack {t d : Matrix V} {T : Finset V} {E b : ℚ}
    (ha : 0 ≤ a) (ok : ∀ i ∈ I, Basic G B Y 1 (e i))
    (box : ∀ u v, 0 ≤ t u v ∧ t u v ≤ 1) (pay : Positive G B Y 1 t)
    (trial : Trial T E b d t) (link : ∀ i ∈ I, ∀ u v, a*e i u v ≤ t u v) :
    Basic G B Y 1 (envelope I a e) ∧ Trial T E b d (envelope I a e) := by
  have le (u v) : envelope I a e u v ≤ t u v :=
    envelope_le _ _ _ (box u v).1 (fun i hi => link i hi u v)
  refine ⟨envelope_basic ha ok (fun u v => (le u v).trans (box u v).2) ?_,
    trial.smaller le⟩
  intro u hu
  exact (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le u v) (G.pos_nn _ _)).trans (pay u hu)

end Polylog.Shared
