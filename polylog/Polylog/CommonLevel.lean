import Polylog.Baseline

namespace Polylog.Fund.Sheet
open Shared Work Anchor
variable {V : Type} [LinearOrder V] {D : Sheet V} {A : Scale} {P : Plan V}
    {r : Request V} (h : D.Ready A r P) (j : ℕ)

def outer (D : Sheet V) (A : Scale) (r : Request V) (j : ℕ) :=
  (D.frame A).index A j (D.reading r j)

def roster (T : Table V) (F : Scene V) (route : Route) (j e : ℕ)
    (read : Owner → Net V) (p : V × V) :=
  if mem : p ∈ T.pairs F then
    read (some (route,j,e,(T.pairOrder F).idxOf ⟨p,mem⟩))
  else Net.empty

theorem roster_baseline (T : Table V) (F : Scene V) (route : Route) (j e : ℕ)
    (read : Owner → Net V) :
    roster T F.baseline route j e read = roster T F route j e read := rfl

theorem replay_eq (L : EventLog V) (k : ℕ) :
    replay h L j k =
      roster (base h j) ((D.schedule A r).scene r j) D.route j (D.outer A r j)
        (L.read (L.length-D.tape.N+k)) := rfl


end Polylog.Fund.Sheet

namespace Polylog.Fund.Sheet
open Shared Work Anchor
variable {V : Type} [LinearOrder V] {D : Sheet V} {A : Scale} {P : Plan V}
    {r : Request V} (h : D.Ready A r P) (j : ℕ)

private theorem time_eq {m n t : ℕ} (a : n ≤ m) (b : t ≤ n) (k : ℕ) :
    m-n+(n-t+k) = m-t+k := by omega

theorem raw_log {L : EventLog V} (nets : D.nets = replay h L)
    (time : D.tape.N ≤ L.length) (k : ℕ) :
    (D.raw A r j).forest k =
      roster (base h j) ((D.schedule A r).scene r j).baseline D.route j (D.outer A r j)
        (L.read (L.length-(D.raw A r j).N+k)) := by
  let t := D.view A r j
  have bound : t.N ≤ D.tape.N := Nat.sub_le ..
  have eq : L.length-D.tape.N+(D.tape.N-t.N+k) = L.length-t.N+k := time_eq time bound k
  have a := congrArg (fun f => f j (D.tape.N-t.N+k)) nets
  refine a.trans ((replay_eq h j L (D.tape.N-t.N+k)).trans ?_)
  refine Eq.trans ?_ (roster_baseline (base h j) ((D.schedule A r).scene r j) D.route j (D.outer A r j) (L.read (L.length-t.N+k))).symm
  exact congrArg (fun n => roster (base h j) ((D.schedule A r).scene r j)
    D.route j (D.outer A r j) (L.read n)) eq


end Polylog.Fund.Sheet

namespace Polylog.Fund.Sheet
open Shared Work Anchor
variable {V : Type} [LinearOrder V] {D : Sheet V} {A : Scale} {P : Plan V}
    {r : Request V} (h : D.Ready A r P) (j : ℕ)

omit [LinearOrder V] in
private theorem agree_fields {X Y : Table V}
    (n : X.N = Y.N) (cap : X.K = Y.K) (size : X.s = Y.s)
    (level : X.H = Y.H) (slots : X.slots = Y.slots)
    (width : X.width = Y.width) (f : X.t₀ = Y.t₀) (t : X.t = Y.t)
    (p : X.path = Y.path) : X = Y := by
  cases X
  cases Y
  simp only at *
  subst_vars
  rfl

omit [LinearOrder V] in
theorem seed_eq {E : Sheet V} {s : Request V} (g : E.Ready A s P)
    (eq : D.route = E.route) : base h j = base g j := by
  have e : D.frame A = E.frame A := congrArg (Route.frame A) eq
  refine agree_fields rfl ?_ ?_ rfl rfl rfl rfl rfl rfl
  · exact congrArg (fun F : Frame => F.s A (j+1)) e
  · exact congrArg (fun F : Frame => F.s A j) e

end Polylog.Fund.Sheet

namespace Polylog.Fund.Visit
open Shared Work Anchor Motion Sheet
variable {V : Type} [LinearOrder V] {A : Scale} {P : Plan V}
    {L : EventLog V} {i j : ℕ} {r s : Request V} {u : Visit A P r} {v : Visit A P s}

structure Level (u : Visit A P r) (v : Visit A P s) (L : EventLog V) (i j : ℕ)
    : Prop extends Earlier L i u v where
  active : u.data.active A r j
  later : v.data.active A s j
  index : u.data.outer A r j = v.data.outer A s j

namespace Level

private theorem index_time {n m a b k : ℕ} (same : n+b = m+a) (bound : a ≤ n)
    (le : k ≤ a) : n-a+k ≤ n ∧ n-a+k = m-b+k := by omega

variable (h : Level u v L i j)
include h

theorem common : base u.ready j = base v.ready j :=
  seed_eq u.ready j v.ready h.route

theorem prior : (u.data.view A r j).Prefix (v.data.view A s j) i L.length :=
  epoch_prefix u.ready v.ready h.active h.later h.route h.width h.tape h.index

theorem scene :
    ((u.data.schedule A r).scene r j).baseline = ((v.data.schedule A s).scene s j).baseline := by
  let t := u.data.view A r j
  let z := v.data.view A s j
  have sets : z.Y 0 = t.Y 0 := h.prior.sets 0 (Nat.zero_le _)
  have f : z.f 0 = t.f 0 := h.prior.values 0 (Nat.zero_le _)
  have cap : (u.data.frame A).s A (j+1) = (v.data.frame A).s A (j+1) :=
    congrArg Table.K h.common
  change (observed (t.Y 0) (t.Y t.N) (t.Y 0).sort t.f t.N
    ((u.data.frame A).s A (j+1)) (Schedule.rho r.τ j)).baseline =
    (observed (z.Y 0) (z.Y z.N) (z.Y 0).sort z.f z.N
      ((v.data.frame A).s A (j+1)) (Schedule.rho s.τ j)).baseline
  simp only [Scene.baseline,observed,sets,f,cap,h.width]

theorem raw_end : (u.data.raw A r j).N ≤ i := by
  have hi := h.first.loaded.1
  rw [L.past_length h.time] at hi
  exact (Nat.sub_le ..).trans hi

theorem raw_forest {k : ℕ} (le : k ≤ (u.data.raw A r j).N) :
    (u.data.raw A r j).forest k = (v.data.raw A s j).forest k := by
  rw [raw_log u.ready j h.first.replay h.first.loaded.1,
      raw_log v.ready j h.second.replay h.second.loaded.1,h.common,h.scene,h.route,h.index,
      L.past_length h.time]
  have same := h.prior.elapsed
  let a := (u.data.raw A r j).N
  let b := (v.data.raw A s j).N
  change i + b = L.length + a at same
  have bound : a ≤ i := h.raw_end
  change k ≤ a at le
  have eq : (L.past i).read (i-a+k) = L.read (L.length-b+k) := by
    funext key
    obtain ⟨le',same'⟩ := index_time same bound le
    rw [L.past_read le',same']
  rw [eq]

variable [Fintype V]

theorem response {k : ℕ} (le : k ≤ (u.data.raw A r j).N) :
    (u.data.raw A r j).response (base u.ready j) (u.ready.scene j h.active) k =
    (v.data.raw A s j).response (base v.ready j) (v.ready.scene j h.later) k :=
  Samples.response_eq _ _ _ _ _ _ h.common h.scene rfl (h.prior.sets _ le).symm
    (h.raw_forest le)

end Level
end Polylog.Fund.Visit
