import Polylog.TailConstant
import Polylog.CommonLevel

namespace Polylog.Fund
open Work Shared Shared.LP Anchor Motion Polylog.Units
variable {V : Type}

structure Tape.Stopped (t : Tape V) : Prop where
  dom : StopsAt t.N t.Y
  point : StopsAt t.N t.f
  clock : StopsAt t.N t.clock

structure Samples.Stopped (S : Samples V) : Prop where
  dom : StopsAt S.N S.Y
  trees : StopsAt S.N S.forest

theorem Tape.Stopped.epoch {t : Tape V} (h : t.Stopped) (b : ℕ) (z : ℚ) (L : ℕ) :
    (t.epoch b z L).Stopped :=
  ⟨h.dom.offset (t.endTime b z L),h.point.offset (t.endTime b z L),
    h.clock.offset (t.endTime b z L)⟩

theorem EventLog.read_stops (L : EventLog V) : StopsAt L.length L.read := by
  intro i hi
  funext k
  rw [EventLog.read,EventLog.read,Nat.sub_eq_zero_of_le hi,Nat.sub_self]

namespace Sheet
variable [LinearOrder V] {D : Sheet V} {A : Scale} {P : Plan V} {r : Request V}
    (h : D.Ready A r P) (j : ℕ) {L : EventLog V}

theorem raw_stops (nets : D.nets = replay h L) (time : D.tape.N ≤ L.length)
    (past : D.tape.Stopped) : (D.raw A r j).Stopped := by
  have v : (D.view A r j).Stopped := past.epoch _ _ _
  refine ⟨v.dom,?_⟩
  let n := (D.raw A r j).N
  have le : n ≤ L.length := (show n ≤ D.tape.N from Nat.sub_le ..).trans time
  intro i hi
  rw [raw_log h j nets time,raw_log h j nets time]
  have hi' : L.length ≤ L.length-n+i := by change n ≤ i at hi; omega
  rw [L.read_stops _ hi',Nat.sub_add_cancel le]

end Sheet

namespace Samples
variable [LinearOrder V] [Fintype V] {S : Samples V} {F : Scene V} {G : Graph V}
    {B : ℚ} (h : S.Stopped) (T : Table V) (p : F.Valid G B)
include h
attribute [local irreducible] Model.run jointAnswer

theorem Stopped.trim (L : ℕ) : (S.trim T p L).Stopped :=
  ⟨h.dom.offset (S.final_time T p L),h.trees.offset (S.final_time T p L)⟩

theorem Stopped.answers :
    StopsAt S.N (jointAnswer (T.form p) S.Y (S.nets T F) (T.pairOrder F) S.grid) := by
  intro i hi
  have e : S.nets T F i = S.nets T F S.N :=
    congrArg (fun f : V × V → Net V => fun q : T.PairId F => f q.val) (h.trees i hi)
  unfold jointAnswer
  rw [h.dom i hi,e]

theorem Stopped.points : StopsAt S.N (S.run T p).x :=
  (h.answers T p).map (fun r => (result r).1)

theorem Stopped.prices : StopsAt S.N (S.run T p).stream.clock := by
  have qs : StopsAt S.N (S.run T p).q := (h.answers T p).map (fun r => (result r).2)
  intro i hi
  change Grid.value (S.Y i ×ˢ ((T.form p).I ×ˢ S.Y i)) ((S.run T p).q i) =
    Grid.value (S.Y S.N ×ˢ ((T.form p).I ×ˢ S.Y S.N)) ((S.run T p).q S.N)
  rw [h.dom i hi,qs i hi]

end Samples

namespace EventLog
variable [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
attribute [local irreducible] Model.run

theorem Running.stopped (h : Running G b k L x) : h.visit.data.tape.Stopped := by
  let m := (chooseScale G.verts.card b).meshSize
  have a : StopsAt L.length (rootAnswer G (k / den G) L.seed.root m) :=
    L.read_stops.map (fun f => (mainModel G (k / den G) (f none)).run m)
  exact ⟨fun _ _ => rfl,a.map (fun y => (result y).1),
    a.map (fun y => Grid.value (G.verts ×ˢ G.verts) (result y).2)⟩

end EventLog
end Polylog.Fund
