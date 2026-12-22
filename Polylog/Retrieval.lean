import Polylog.EventLog

/-! The only problem-specific operation left in this interface is
retrieving a visit. Storage, placement of the transferred forest, the
root observations and the proof invariant are fixed. -/
namespace Polylog.Fund
open Shared Work Shared.LP Polylog.Units
variable {V : Type} [LinearOrder V]

abbrev Lookup (A : Scale) (P : Plan V) :=
  EventLog V → RootPoint V → Address V → (r : Request V) → Option (Visit A P r)

namespace Visit
variable {A : Scale} {P : Plan V} {r : Request V} (u : Visit A P r)
def owner := Route.owner A u.data.route

structure Located (L : EventLog V) : Prop where
  latest : u.tree = L.latest u.owner
  domain : u.owner = none → u.domain = P.G.verts

theorem Located.root {L : EventLog V} {j : ℕ} (p : u.Located L)
    (step : Net.Step P.G P.B u.domain u.tree u.domain (u.patch j))
    (ok : L.RootOK P.G P.B) :
    (L.save u.owner (u.patch j)).RootOK P.G P.B := by
  apply EventLog.RootOK.save ok
  intro eq
  rw [p.domain eq,p.latest,eq] at step
  exact step

end Visit

namespace Lookup
variable {A : Scale} {P : Plan V} [Fintype V] (f : Lookup A P)

def read (L : EventLog V) (x : RootPoint V) : Reader V (Option ℕ) := fun a r =>
  match (f L x a r).map (fun u => Sheet.input u.ready) with
  | none => .error none
  | some I =>
    match I.source.prepare with
    | .error j => .error (some j)
    | .ok M => .ok M

variable (G : Graph V) [DecidableRel G.hard] (b k : ℕ)
    (d : Lookup (chooseScale G.verts.card b) (Machine.plan G b k))

def reached (L : EventLog V) (x : RootPoint V) (a : Address V) (r : Request V) :=
  (mainModel G (k / den G) (L.latest none)).run (chooseScale G.verts.card b).meshSize = some x ∧
  Reader.Reach (Machine.plan G b k) (read d L x) (Store.root G b k x) a r ∧ ¬r.small

/-- Admissible logs are built from the empty log by one local edit.
No theorem about the output of the traversal is assumed. -/
inductive Generated : Shelf V → EventLog V → Prop
  | start : Generated Shelf.empty []
  | next {J L x a r u j} : Generated J L → reached G b k d L x a r →
      d L x a r = some u → u.Local J → u.Located L → u.blocked j →
      Net.Step G (k / den G) u.domain u.tree u.domain (u.patch j) →
      Generated (J.store u j) (L.save u.owner (u.patch j))

def Complete :=
  ∀ J L, Generated G b k d J L → ∀ x a r, reached G b k d L x a r →
    ∃ u, d L x a r = some u ∧ u.Local J ∧ u.Located L

def notebook : Notebook (EventLog V) (chooseScale G.verts.card b) (Machine.plan G b k) where
  start := []
  inv := Generated G b k d
  tree L := L.latest none
  lookup := d
  save L _ _ _ u _ T := L.save u.owner T

attribute [local irreducible] Model.run Schedule.Source.prepare

theorem root {J L} (h : Generated G b k d J L) : L.RootOK G (k / den G) := by
  induction h with
  | start => exact EventLog.init _ _
  | next _ _ _ _ loc _ step ih => exact Visit.Located.root _ loc step ih

theorem checked (ok : Complete G b k d) :
    Notebook.Valid G b k (notebook G b k d) := by
  refine ⟨.start,fun _ _ h => (root G b k d h).legal,?_,?_⟩
  · rintro J L x a r ⟨h,q,path,large⟩
    obtain ⟨u,hit,v,_⟩ := ok J L h x a r ⟨q,path,large⟩
    exact ⟨u,hit,v⟩
  · rintro J L x a r ⟨h,q,path,large⟩ u hit v j fail step
    have rq : reached G b k d L x a r := ⟨q,path,large⟩
    obtain ⟨w,got,_,loc⟩ := ok J L h x a r rq
    change d L x a r = some u at hit
    have wu : w = u := Option.some.inj (got.symm.trans hit)
    subst w
    exact Generated.next h rq hit v loc fail step

end Lookup
end Polylog.Fund

namespace Polylog.Fund.Lookup
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V]

def atBudget (G : Graph V) [DecidableRel G.hard] (b k : ℕ)
    (d : Lookup (chooseScale G.verts.card b) (Machine.plan G b k)) :=
  Provider.atBudget G b k (notebook G b k d).registry.provider

/-- All updates and the allocation of forests are handled by the log.
The outstanding hypothesis concerns the read at each reachable request. -/
theorem approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) [DecidableRel G.hard]
      (d : ∀ k, Lookup (chooseScale G.verts.card b) (Machine.plan G b k)),
      (0 < G.verts.card → ∀ k, Complete G b k (d k)) → (∃ g, G.feasible g) →
      ∃ f g, Store.solve G b (fun k => atBudget G b k (d k)) = some f ∧
        G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨e,pos,ratio⟩ :=
    Registry.approximation (V := V) (S := Shelf V × EventLog V) ε he
  refine ⟨e,pos,?_⟩
  intro G _ d p
  exact ratio G (fun k => (notebook G e k (d k)).registry)
    (fun n k => Notebook.checked G e k _ (checked G e k _ (p n k)))

end Polylog.Fund.Lookup
