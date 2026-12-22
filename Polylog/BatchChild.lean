import Polylog.BatchPage

/-! A child transition uses just the batch for the ticket's level.
It needs the inner stamp and the uncompressed history. It does not
build a page for any of the other levels. -/
namespace Polylog.Fund.Sheet
open Shared Work Anchor Motion Finset
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P) {j : ℕ} (a : D.active A r j)

def refLevel : LevelData V :=
  ⟨(D.raw A r j).offset (base h j) (h.scene j a) A.L,
   (selected h j).freeze (base h j) (h.scene j a),
   (solved h a).stream.clock,(solved h a).stream.error,((selected h j).answer (base h j)
     (h.scene j a)).isSome⟩

theorem levelData_eq (st : (D.raw A r j).Stopped) :
    levelData h a = refLevel h a := by
  rw [levelData,Samples.evaluate_eq _ _ _ _ st]
  unfold refLevel solved selected
  rw [dite_eq_left a]
  rfl

variable (j) (d : LevelData V)

def levelTime : ℕ := (D.frame A).index A j
  ⟨0,d.clock d.table.N,r.Y.card,(base h j).width⟩

def seriesData : IntervalData V :=
  let t := D.view A r j
  let T := { base h j with N := d.table.N, path := d.table.path, t₀ := d.table.t₀, t := d.table.t }
  ⟨t.Y,t.f,(t.Y 0).sort,T,widthAt r j⟩

def fromOld (domain : Finset V) : Snapshot V :=
  let v := D.view A r j
  let I := seriesData h j d
  let sets (i) := I.old (d.start+i) i
  let t := Tape.restrict sets v (fun i => d.start+i) d.table.N
  let code := Digit.old j (D.outer A r j) (levelTime h j d)
  let F := (D.schedule A r).scene r j
  ⟨code :: D.route,domain,(base h j).K,r.m-(j+1),F.radius/65536,Packed.capture t⟩

def fromWindow (active : D.active A r j) (x : Window h j) : Snapshot V :=
  let I := seriesData h j d
  let sets (i) := I.window (d.start+i) i x.center x.coord
  let T := base h j
  let F := (D.schedule A r).scene r j
  let pair := Table.pair F x.center x.opponent
  let t : Tape V := ⟨sets,fun i v => d.table.path i (v.1,pair,v.2),
    d.table.N,d.clock,d.error⟩
  let rank := (T.pairOrder F).idxOf (x.pair active)
  let code := Digit.window j (D.outer A r j) (levelTime h j d) A.P rank x.index
  ⟨code :: D.route,r.Y,T.s/T.H,P.J,T.width/4,Packed.capture t⟩

end Polylog.Fund.Sheet

namespace Polylog.Fund.Visit
open Shared Work Sheet
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}
    {L : EventLog V} {r : Request V} (u : Visit A P r)

theorem active_old {j} (p : u.hasChild L (.old j)) : u.data.active A r j := by
  obtain ⟨_,_,ch⟩ := p
  cases ch with
  | old a _ _ _ => exact a

theorem active_window {j c q w} (p : u.hasChild L (.window j c q w)) :
    u.data.active A r j := by
  obtain ⟨_,_,ch⟩ := p
  generalize e : Ticket.window j c q w = t at ch
  cases ch with
  | old => cases e
  | window a x path yes ns =>
    obtain ⟨rfl,_,_,_⟩ := Ticket.window.inj e
    exact a

def nextSnap (L : EventLog V) : (t : Ticket V) → u.hasChild L t → Snapshot V
  | .old j, p =>
    let d := levelData u.ready (u.active_old p)
    fromOld u.ready j d u.domain
  | .window j c q w, p =>
    let a := u.active_window p
    let d := levelData u.ready a
    fromWindow u.ready j d a (u.decodeWindow j c q w (u.allowed L p))

variable {u}
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

theorem Child.nextSnap_eq {s : Request V} {v : Visit A P s} {t : Ticket V}
    (c : u.Child L t s v) (p : u.hasChild L t)
    (st : ∀ j, (u.data.raw A r j).Stopped) :
    u.nextSnap L t p = v.snapshot := by
  cases c with
  | @old j a path yes ns =>
    rw [nextSnap,levelData_eq u.ready a (st j)]
    rfl
  | @window j a x path yes ns =>
    have eq : u.decodeWindow j x.center x.opponent.val x.index (u.allowed L p) = x :=
      Window.unique rfl rfl rfl
    rw [nextSnap]
    dsimp only
    rw [levelData_eq u.ready a (st j),eq]
    rfl

end Polylog.Fund.Visit
