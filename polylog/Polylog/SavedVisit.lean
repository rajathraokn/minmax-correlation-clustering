import Polylog.SavedTape
import Polylog.DecodePath

/-! A snapshot contains a finite tape and the parameters needed to
rebuild a visit. The request's distance function comes from the last
observation. The event log supplies the owner and all retained forests. -/
namespace Polylog.Fund
open Work Shared Sheet
variable {V : Type} [LinearOrder V] {A : Scale} {P : Plan V} {r : Request V}

def Sheet.blank (D : Sheet V) : Sheet V := { D with nets := fun _ _ _ => .empty }

omit [LinearOrder V] in
theorem Sheet.Ready.blank {D : Sheet V} (h : D.Ready A r P) :
    D.blank.Ready A r P :=
  ⟨h.path,h.align,h.feed,h.last,h.point,h.precision,h.span⟩

theorem Sheet.refill {D E : Sheet V} {L : EventLog V} {s : Request V}
    (h : D.Ready A r P) (p : E.Ready A s P)
    (er : r = s) (ed : D = E.blank) (stored : E.nets = replay p L) : reload h L = E := by
  subst s D
  change ({ E with nets := replay p L } : Sheet V) = E
  rw [← stored]

omit [LinearOrder V] in
theorem same_visit {s : Request V} {u : Visit A P r} {v : Visit A P s}
    (e : r = s) (data : u.data = v.data) (domain : u.domain = v.domain) (tree : u.tree = v.tree) :
    (⟨r,u⟩ : VisitAt A P) = ⟨s,v⟩ := by
  subst s
  cases u
  cases v
  simp only at data domain tree
  subst_vars
  rfl

variable [Fintype V]

structure Snapshot (V : Type) [LinearOrder V] [Fintype V] where
  route : Route
  domain : Finset V
  k : ℕ
  m : ℕ
  radius : ℚ
  saved : Packed.Buffer V

namespace Snapshot
variable (z : Snapshot V)

def request : Request V :=
  let t := z.saved.tape
  ⟨z.k,z.m,t.Y t.N,fun i j => t.f t.N (i,j),z.radius⟩

def data : Sheet V := ⟨z.route,z.saved.tape,fun _ _ _ => .empty⟩

def restore (L : EventLog V) (ready : z.data.Ready A z.request P) : VisitAt A P :=
  ⟨z.request,⟨reload ready L,reload_ready ready L,z.domain,L.latest (Route.owner A z.route)⟩⟩

end Snapshot

namespace Visit
variable (u : Visit A P r)

def snapshot : Snapshot V :=
  ⟨u.data.route,u.domain,r.k,r.m,r.τ,Packed.capture u.data.tape⟩

variable (st : u.data.tape.Stopped)
include st

theorem request_eq : u.snapshot.request = r := by
  rw [snapshot,Snapshot.request]
  dsimp only
  rw [Packed.capture_eq st,u.ready.last,u.ready.point]

theorem data_eq : u.snapshot.data = u.data.blank := by
  rw [snapshot,Snapshot.data]
  dsimp only
  rw [Packed.capture_eq st]
  rfl

theorem snapshot_ready : u.snapshot.data.Ready A u.snapshot.request P := by
  rw [u.data_eq st,u.request_eq st]
  exact u.ready.blank

theorem restore_eq {L : EventLog V} (p : u.Supported L) :
    u.snapshot.restore L (u.snapshot_ready st) = ⟨r,u⟩ := by
  apply same_visit (u.request_eq st) _ rfl p.loc.latest.symm
  exact Sheet.refill _ u.ready (u.request_eq st) (u.data_eq st) p.replay

end Visit

namespace Track
variable {G : Graph V} [DecidableRel G.hard] {b k : ℕ} {L : EventLog V}
    {x : RootPoint V} {a : Address V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (h : Track G b k L x a r u)
include h

theorem cells : u.snapshot.saved.cells ≤
    (L.length+1)*((Fintype.card V)^2 + Fintype.card V + 1) :=
  (Packed.cells_bound _).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ h.supported.loaded.1))

theorem restored : u.snapshot.restore L (u.snapshot_ready h.stopped) = ⟨r,u⟩ :=
  u.restore_eq h.stopped h.supported

end Track
end Polylog.Fund
