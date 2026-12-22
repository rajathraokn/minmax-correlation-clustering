import Polylog.Steps

/-! A trace is generated solely from the root answer, an event log and
the two child rules. The proof of a child's eligibility uses the
parent's retained LP paths. It assumes no path for the child itself. -/
namespace Polylog.Fund
open Work Shared Sheet Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ) (L : EventLog V) (x : RootPoint V)

inductive Track : Address V → (r : Request V) →
    Visit (chooseScale G.verts.card b) (Machine.plan G b k) r → Prop
  | root (h : EventLog.Running G b k L x) : Track [] (Store.root G b k x) h.visit
  | step {a r s t u v} : Track a r u → Visit.Child u L t s v → Track (t::a) s v

namespace Track
variable {G b k L x} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (h : Track G b k L x a r u)
include h

theorem supported : u.Supported L := by
  induction h with
  | root p => exact p.supported
  | step _ c ih => exact c.supported ih

/-- Only the immediate owner of a window needs to be identified.
Across intervening old children the supplier domain does not change. -/
theorem parent {p : Route} {j e q : ℕ} (key : u.owner = some (p,j,e,q)) :
    ∃ a' r' w, Track G b k L x a' r' w ∧ w.data.route = p ∧
      w.data.active (chooseScale G.verts.card b) r' j ∧
      (w.data.frame (chooseScale G.verts.card b)).index (chooseScale G.verts.card b)
        j (w.data.reading r' j) = e ∧ u.domain = r'.Y := by
  induction h with
  | root _ => change none = some _ at key; contradiction
  | @step a r s t w z prior c ih =>
    cases c with
    | old act paths yes ns =>
      change Route.owner _ (oldDigit w.ready act :: w.data.route) = _ at key
      unfold oldDigit at key
      rw [Route.owner_old] at key
      exact ih key
    | @window i act win paths yes ns =>
      change Route.owner _ (windowDigit w.ready act (win.pair act) win.index :: w.data.route) = _ at key
      rw [query_owner _ _ _ win.slot_lt] at key
      unfold queryKey at key
      simp only [Option.some.injEq,Prod.mk.injEq] at key
      obtain ⟨rfl,rfl,rfl,rfl⟩ := key
      exact ⟨a,r,w,prior,rfl,act,rfl,rfl⟩

end Track
end Polylog.Fund

/-! Any selection of a reconstructed visit suffices. This reference
selection is noncomputable. It isolates the consistency argument
from the implementation of a total read on malformed addresses. -/
namespace Polylog.Fund.Lookup
open Shared Work Sheet Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ)

noncomputable def pick : Lookup (chooseScale G.verts.card b) (Machine.plan G b k) := by
  classical
  exact fun L x a r => if h : ∃ u, Track G b k L x a r u then some h.choose else none

variable {G b k} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem picked (hit : pick G b k L x a r = some u) : Track G b k L x a r u := by
  classical
  unfold pick at hit
  split at hit
  next h => cases Option.some.inj hit; exact h.choose_spec
  next => contradiction

theorem picks (h : Track G b k L x a r u) :
    ∃ v, pick G b k L x a r = some v ∧ Track G b k L x a r v := by
  classical
  have ex : ∃ u, Track G b k L x a r u := ⟨_,h⟩
  have hit : pick G b k L x a r = some ex.choose := dite_eq_left ex
  exact ⟨_,hit,ex.choose_spec⟩

attribute [local irreducible] Shared.LP.Model.run Schedule.Source.prepare

theorem prepared_of_read {M : Page V}
    (hit : pick G b k L x a r = some u)
    (ok : read (pick G b k) L x a r = .ok M) : (source u.ready).prepare = .ok M := by
  rw [read,hit] at ok
  simp only [Option.map_some,input] at ok
  cases eq : (source u.ready).prepare with
  | error j => simp [eq] at ok
  | ok m => simp [eq] at ok; rw [ok]

theorem complete_of_local (sz : 0 < G.verts.card) (pos : 0 < b)
    (localAt : ∀ J L, Generated G b k (pick G b k) J L →
      ∀ x a r u, Track G b k L x a r u → u.Local J) :
    Complete G b k (pick G b k) := by
  rintro J L gen x path s ⟨query,reach,ns⟩
  have run : EventLog.Running G b k L x := ⟨sz,pos,root G b k _ gen,query⟩
  induction reach with
  | start =>
    obtain ⟨w,hit,h⟩ := picks (Track.root run)
    exact ⟨w,hit,localAt J L gen _ _ _ _ h,h.supported.loc⟩
  | step prev large ok mem ih =>
    obtain ⟨w,hit,v,_⟩ := ih large
    have h := picked hit
    obtain ⟨z,c⟩ := w.descend L v.paths (prepared_of_read hit ok) mem ns
    obtain ⟨v',eq,h'⟩ := picks (h.step c)
    exact ⟨v',eq,localAt J L gen _ _ _ _ h',h'.supported.loc⟩

end Polylog.Fund.Lookup
