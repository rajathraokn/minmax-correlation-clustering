import Polylog.Inherit

/-! Address digits come from the two actual clock readings. A child
with no vertices terminates before an address is needed. -/
namespace Polylog.Fund.Sheet
open Shared Work Motion Anchor Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)

def solved := (selected h j).run (base h j) (h.scene j a)

def success := ((selected h j).answer (base h j) (h.scene j a)).isSome = true
def inner : Reading :=
  ⟨0,(solved h a).stream.clock (solved h a).N,r.Y.card,(base h j).width⟩

def oldDigit := Digit.old j ((D.frame A).index A j (D.reading r j))
  ((D.frame A).index A j (inner h a))

abbrev Pair := (base h j).PairId ((D.schedule A r).scene r j)

def windowDigit (q : Pair h (j := j)) (w : ℕ) :=
  Digit.window j ((D.frame A).index A j (D.reading r j))
    ((D.frame A).index A j (inner h a)) A.P
    (((base h j).pairOrder ((D.schedule A r).scene r j)).idxOf q) w

attribute [local irreducible] Shared.LP.Model.run
variable (paths : Paths h) (yes : success h a)
include paths yes

theorem solved_valid : (solved h a).Valid :=
  (h.sound paths j a).run_valid yes

theorem inner_seen : (D.frame A).Seen A j (inner h a) := by
  have eq : ((D.schedule A r).scene r j).Y = r.Y := (h.current j a).last
  have size := h.align.size
  rw [← h.align.capacity,← eq] at size
  have b := Frame.joint_reading h.align.params (j := j) (T := base h j) (p := h.scene j a)
    (solved_valid h a paths yes) (h.sound paths j a).last size rfl (h.wide j)
  rw [eq] at b
  exact b

theorem old_legal (pos : 0 < (D.frame A).s A (j+1)) :
    Route.Legal A (oldDigit h a :: D.route) :=
  .down h.path (Route.old h.align.params (a.1.trans_eq h.align.rem.symm) pos
    (h.seen a) (inner_seen h a paths yes))

theorem window_legal (big : A.H ≤ (D.frame A).s A j) (q : Pair h (j := j))
    {w : ℕ} (slot : w < A.P) : Route.Legal A (windowDigit h a q w :: D.route) := by
  have eq : ((D.schedule A r).scene r j).Y = r.Y := (h.current j a).last
  have size := h.align.size
  rw [← h.align.capacity,← eq] at size
  have pair := Frame.pair_number h.align.params (j := j) (h.scene j a) size rfl (base h j) q
  exact .down h.path (Route.window h.align.params (a.1.trans_eq h.align.rem.symm) big
    (h.seen a) (inner_seen h a paths yes) pair slot)

omit yes in
theorem precise_joint : A.Precise (solved h a).stream.error := by
  let U := selected h j
  have eq : ((D.schedule A r).scene r j).Y = U.Y U.N := (h.sound paths j a).last
  have bound := h.limit j a
  rw [eq] at bound
  have grid : U.grid = A.meshSize := by
    unfold U selected
    rw [dite_eq_left a]
    rfl
  have dim : (solved h a).stream.d ≤ A.bound :=
    Scale.bound_joint bound (U.pair_count (base h j) (h.scene j a) eq)
  refine ⟨_,dim,?_⟩
  unfold Stream.error
  rw [show (solved h a).stream.m = A.meshSize from grid]

theorem projected {Z : ℕ → Finset V} {n : ℕ} {u : ℕ → ℕ} (q : Pair h (j := j))
    (big : A.H ≤ (D.frame A).s A j) (mono : Monotone u) (last : u n ≤ (solved h a).N)
    (grow : ∀ i k, i ≤ k → k ≤ n → Z i ⊆ Z k)
    (sub : ∀ i ≤ n, Z i ⊆ (solved h a).Y (u i)) :
    (Tape.projected (solved h a) q.val Z u n).Certified A P ((D.frame A).window A j) := by
  have step : (D.frame A).s A (j+1) ≤ (D.frame A).s A j :=
    (Nat.le_mul_of_pos_left _ (show 0 < A.H by have : 2 ≤ A.H := h.align.params.params.two; omega)).trans
      (h.align.params.quota j)
  have cap : Quota.threshold (base h j).K ≤ (D.frame A).s A j :=
    (Quota.parameters _).2.2.trans (max_le a.2 step)
  exact Tape.window (solved_valid h a paths yes) rfl rfl q.property (precise_joint h a paths)
    ((h.sound paths j a).epoch yes)
    ((D.schedule A r).seed_width h.align.params.params j) cap h.align.params big mono last grow sub

end Polylog.Fund.Sheet
