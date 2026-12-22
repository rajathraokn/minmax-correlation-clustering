import Polylog.BatchLevel
import Polylog.SavedVisit

namespace Polylog.Fund.Sheet
open Shared Work Anchor
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P)

def levelData {j : ℕ} (a : D.active A r j) :=
  (D.raw A r j).evaluate (base h j) (h.scene j a) A.L

def storedLevel (j : ℕ) :=
  if a : D.active A r j then (levelData h a).output ((D.schedule A r).scene r j)
  else none

def storedPage := (D.schedule A r).load r (base h 0) (storedLevel h)

theorem storedLevel_eq (past : D.tape.Stopped)
    {L : EventLog V} (nets : D.nets = replay h L) (time : D.tape.N ≤ L.length) :
    storedLevel h = (source h).level := by
  funext j
  by_cases a : D.active A r j
  · rw [storedLevel,dite_eq_left a,levelData,
      Samples.output_eq _ _ _ _ (raw_stops h j nets time past)]
    rw [Schedule.Source.level,dite_eq_left (show ((D.schedule A r).series r).active j from a)]
    change _ = (selected h j).build (base h j) (h.scene j a)
    rw [selected,dite_eq_left a]
  · rw [storedLevel,dite_eq_right a,Schedule.Source.level]
    rw [dite_eq_right (show ¬((D.schedule A r).series r).active j from a)]

end Polylog.Fund.Sheet

namespace Polylog.Fund.Track
open Shared Work Sheet
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (path : Track G b k L x a r u)
include path

theorem raw_constant (j : ℕ) : (u.data.raw (chooseScale G.verts.card b) r j).Stopped :=
  raw_stops u.ready j path.supported.replay path.supported.loaded.1 path.stopped

theorem storedPage_eq :
    storedPage u.ready = (input u.ready).source.prepare := by
  rw [storedPage,storedLevel_eq u.ready path.stopped path.supported.replay path.supported.loaded.1]
  rfl

theorem batch_bounds {j : ℕ} (active : u.data.active (chooseScale G.verts.card b) r j) :
    let S := u.data.raw (chooseScale G.verts.card b) r j
    let B := S.batch (base u.ready j) (u.ready.scene j active)
    B.rows.size ≤ L.length+1 ∧
      (B.rows.toList.map Packed.cells).sum ≤ (L.length+1)*(2*(Fintype.card V)^4) := by
  let S := u.data.raw (chooseScale G.verts.card b) r j
  have n : S.N ≤ u.data.tape.N := Nat.sub_le ..
  have le := Nat.succ_le_succ (n.trans path.supported.loaded.1)
  obtain ⟨len,sz⟩ := S.batch_size (base u.ready j) (u.ready.scene j active)
  exact ⟨len.trans_le le,sz.trans (Nat.mul_le_mul_right _ le)⟩

end Polylog.Fund.Track
