import Polylog.TailSamples

/-! Every generated tape eventually repeats its final observation.
No assumption is made about arbitrary feeds or arbitrary request paths. -/
namespace Polylog.Fund.Sheet
open Shared Work Anchor Motion
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)
    (past : D.tape.Stopped) (raw : (D.raw A r j).Stopped)

attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

include raw in
theorem selected_stops : (selected h j).Stopped := by
  unfold selected
  split
  · exact raw.trim _ _ _
  · exact raw

include a raw in
theorem path_stops :
    StopsAt (interval h a).table.N (interval h a).table.path :=
  (selected_stops h raw).points (base h j) (h.scene j a)

include a in
theorem shift_ge {i : ℕ} (le : finish h (j := j) ≤ i) :
    (D.view A r j).N ≤ shift h a i :=
  (shift_end h a).symm.le.trans (shift_mono h a le)

include past raw a
theorem old_stops : (oldTape h a).Stopped := by
  have v : (D.view A r j).Stopped := past.epoch _ _ _
  have dom : StopsAt (finish h (j := j)) (oldSets h a) := by
    intro i hi
    have same := IntervalData.old_stops (I := interval h a)
      v.dom v.point (path_stops h a raw) (shift_ge h a hi) hi
    unfold oldSets
    rw [shift_end]
    exact same
  refine ⟨dom,?_,?_⟩
  · intro i hi
    change (D.view A r j).f (shift h a i) = (D.view A r j).f (shift h a (finish h (j := j)))
    rw [shift_end]
    exact v.point _ (shift_ge h a hi)
  · intro i hi
    change (D.view A r j).clock (shift h a i) =
      (D.view A r j).clock (shift h a (finish h (j := j)))
    rw [shift_end]
    exact v.clock _ (shift_ge h a hi)

theorem Window.stopped (x : Window h j) : (x.tape a).Stopped := by
  have v : (D.view A r j).Stopped := past.epoch _ _ _
  have s := selected_stops h raw
  have dom : StopsAt (finish h (j := j)) (x.sets a) := by
    intro i hi
    have same := IntervalData.window_stops (I := interval h a)
      v.dom v.point (path_stops h a raw) (shift_ge h a hi) hi x.center x.coord
    unfold Window.sets
    rw [shift_end]
    exact same
  refine ⟨dom,?_,s.prices _ (h.scene j a)⟩
  exact (s.points (base h j) (h.scene j a)).map
    (fun f => fun t : V × V => f (t.1,(x.pair a).val,t.2))

end Polylog.Fund.Sheet

namespace Polylog.Fund
open Work Shared Sheet
variable {V : Type} [LinearOrder V] [Fintype V] {L : EventLog V}

theorem Visit.Child.stopped {A : Scale} {P : Plan V} {r s : Request V}
    {u : Visit A P r} {v : Visit A P s} {t : Ticket V} (c : u.Child L t s v)
    (p : u.Supported L) (past : u.data.tape.Stopped) : v.data.tape.Stopped := by
  have raw (j) := raw_stops u.ready j p.replay p.loaded.1 past
  cases c with
  | @old j a _ _ _ => exact old_stops u.ready a past (raw j)
  | @window j a x _ _ _ => exact Window.stopped u.ready a past (raw j) x

theorem Track.stopped {G : Graph V} [DecidableRel G.hard] {b k : ℕ}
    {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (h : Track G b k L x a r u) : u.data.tape.Stopped := by
  induction h with
  | root init => exact init.stopped
  | step prev c ih => exact c.stopped prev.supported ih

end Polylog.Fund
