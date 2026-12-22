import Polylog.FreezeAt

/-! No change after the last observation. This stronger property
ensures that a finite array with clamped indices represents the entire
function, including indices outside its intended range. -/
namespace Polylog
open Finset
variable {α V J : Type} {n : ℕ}

def StopsAt (n : ℕ) (f : ℕ → α) := ∀ i, n ≤ i → f i = f n

namespace StopsAt
variable {f : ℕ → α} (h : StopsAt n f)
include h

theorem clamp (i : ℕ) : f (min i n) = f i := by
  rcases le_total i n with le|le
  · rw [min_eq_left le]
  · rw [min_eq_right le]
    exact (h i le).symm

theorem offset {s m : ℕ} (e : s+m = n) :
    StopsAt m (fun i => f (s+i)) := by
  intro i hi
  change f (s+i) = f (s+m)
  rw [e]
  exact h _ (by rw [← e]; exact Nat.add_le_add_left hi s)

theorem map {β : Type} (g : α → β) : StopsAt n (fun i => g (f i)) :=
  fun i hi => congrArg g (h i hi)

end StopsAt

namespace Motion
theorem marked_stops {f : ℕ → V × J → ℚ} (h : StopsAt n f)
    (T : Finset V) (B : Finset J) (b : ℕ) (z : ℚ) :
    StopsAt n (fun i => marked T B f i b z) := by
  intro i hi
  apply Subset.antisymm _ (marked_grows hi)
  intro x hx
  obtain ⟨m,t,_,big⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨m,min t n,mem_range.mpr (Nat.lt_succ_of_le (min_le_right ..)),?_⟩
  rw [h.clamp]
  exact big

end Motion

namespace Anchor.IntervalData
open Shared Motion
variable [DecidableEq V] {I : IntervalData V}
    (dom : StopsAt n I.Y) (metric : StopsAt n I.f)
include dom metric

theorem frame_stops : StopsAt n I.frame := by
  intro i hi
  unfold frame observed
  have m := marked_stops metric (I.Y 0) (I.Y 0) (Quota.threshold I.table.K) I.z i hi
  dsimp only at m
  rw [dom i hi,metric i hi,m]

variable (path : StopsAt I.table.N I.table.path)
include path

theorem bad_stops {i j : ℕ} (hi : n ≤ i) (hj : I.table.N ≤ j) :
    I.bad i j = I.bad n I.table.N := by
  rw [bad,bad,frame_stops dom metric i hi]
  have same : (I.atTime j).shifted (I.frame n) = (I.atTime I.table.N).shifted (I.frame n) :=
    marked_stops path _ _ _ _ j hj
  unfold Table.exceptions
  rw [same]
  rfl

theorem old_stops {i j : ℕ} (hi : n ≤ i) (hj : I.table.N ≤ j) :
    I.old i j = I.old n I.table.N := by
  rw [old,old,bad_stops dom metric path hi hj,dom i hi]

theorem window_stops {i j : ℕ} (hi : n ≤ i) (hj : I.table.N ≤ j)
    (c : V) (x : Table.Index (I.frame 0) c × ℕ) :
    I.window i j c x = I.window n I.table.N c x := by
  have eq := bad_stops dom metric path hi hj
  exact congrArg (fun E => ((I.atTime j).bank (I.frame i) c).domain E x) eq

end Anchor.IntervalData
end Polylog
