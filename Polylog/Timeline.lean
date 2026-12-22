import Polylog.DomainGrowth
import Polylog.Branches

/-! Reconstruct the history of a child, even if it has never been
visited before. Time zero for both children is the joint epoch start.
Their old marks can have an earlier baseline. -/
namespace Polylog.Anchor.IntervalData
open Finset
variable {V : Type} [DecidableEq V] (I : IntervalData V)

theorem window_sub {k : ℕ} (le : I.Y 0 ⊆ I.Y k) (t : ℕ) (c : V)
    (x : Table.Index (I.frame 0) c × ℕ) : I.window k t c x ⊆ I.Y k := by
  refine (I.atTime t).window_inside (I.frame k) le ?_ c x
  intro u hu
  rcases mem_union.mp hu with add | marked
  · exact (mem_sdiff.mp add).1
  · exact le (mem_filter.mp marked).1

end Polylog.Anchor.IntervalData

namespace Polylog.Fund.Sheet
open Shared Work Motion Anchor Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)

def interval : IntervalData V :=
  let t := D.view A r j
  ⟨t.Y,t.f,(t.Y 0).sort,(selected h j).freeze (base h j) (h.scene j a),widthAt r j⟩

def shift (i : ℕ) :=
  (D.raw A r j).offset (base h j) (h.scene j a) A.L + i

def finish := (selected h j).N
def full := ((selected h j).freeze (base h j) (h.scene j a)).compact ((D.schedule A r).scene r j)

theorem shift_mono : Monotone (shift h a) := fun _ _ le => Nat.add_le_add_left le _

theorem shift_end : shift h a (finish h (j := j)) = (D.view A r j).N := by
  unfold finish selected
  rw [dite_eq_left a]
  exact (D.raw A r j).final_time (base h j) (h.scene j a) A.L

include a in
theorem finish_le :
    finish h (j := j) ≤ D.tape.N := by
  have final := shift_end h a
  unfold shift at final
  have tail : (D.view A r j).N ≤ D.tape.N := Nat.sub_le ..
  exact (Nat.le_add_left _ _).trans (final.le.trans tail)

theorem shift_domain (i : ℕ) :
    (solved h a).Y i = (D.view A r j).Y (shift h a i) := by
  unfold solved selected
  rw [dite_eq_left a]
  rfl

theorem shift_growth {i k : ℕ} (le : i ≤ k) (endTime : k ≤ finish h (j := j)) :
    (D.view A r j).Y (shift h a i) ⊆ (D.view A r j).Y (shift h a k) :=
  (h.current j a).feed.grows _ _ (shift_mono h a le)
    ((shift_mono h a endTime).trans_eq (shift_end h a))

theorem shift_inside {i : ℕ} (hi : i ≤ finish h (j := j)) :
    (D.view A r j).Y 0 ⊆ (D.view A r j).Y (shift h a i) :=
  (h.current j a).feed.grows _ _ (Nat.zero_le _)
    ((shift_mono h a hi).trans_eq (shift_end h a))

theorem full_valid (paths : Paths h) (yes : success h a) :
    (full h a).Valid ((D.schedule A r).scene r j) P.G P.B :=
  ((h.sound paths j a).frozen yes (h.align.observed (h.current j a)).2
    (h.align.params.quota j) ((D.schedule A r).seed_width h.align.params.params j) rfl).compact

end Polylog.Fund.Sheet
