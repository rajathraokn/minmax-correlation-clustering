import Polylog.Registry

/-! Replace the entire journal obligation on a cache implementation
with a comparison against the latest failed visit at each address
and level. The proof remembers only that visit and its new forest. -/
namespace Polylog.Fund
open Work Shared Finset

structure Receipt (V : Type) where
  data : Sheet V
  need : Request V
  domain : Finset V
  tree : Net V

abbrev Shelf (V : Type) := Route × ℕ → Option (Receipt V)

namespace Shelf
variable {V : Type} (L : Shelf V) (A : Scale) (P : Plan V) (J : Journal)

def empty : Shelf V := fun _ => none

def Covers :=
  ∀ x ∈ J.failures, ∃ d, L (x.1,x.2.1) = some d ∧
    d.data.route = x.1 ∧ d.data.banned A d.need P x.2.1 d.domain d.tree x

theorem init : (empty (V := V)).Covers A P Journal.start := by
  intro x mem
  exact (notMem_empty _ mem).elim

variable [LinearOrder V] {A P} {r : Request V} (u : Visit A P r)

def store (j : ℕ) : Shelf V :=
  Function.update L (u.data.route,j) (some ⟨u.data,r,u.domain,u.patch j⟩)

def Follows :=
  ∀ j, u.data.active A r j → ∀ d, L (u.data.route,j) = some d →
    r.τ = d.need.τ ∧ d.data.tape.Continues u.data.tape ∧
      Net.Step P.G P.B d.domain d.tree u.domain u.tree

variable {L J u} (h : L.Covers A P J)
include h

theorem Covers.prior (link : L.Follows u) (j : ℕ) (a : u.data.active A r j) :
    u.data.protectedAt A r P j J u.domain u.tree := by
  intro x mem loc lvl
  obtain ⟨d,get,eq,old⟩ := h x mem
  rw [loc,lvl] at get
  obtain ⟨rad,tape,step⟩ := link j a d get
  rw [lvl] at old
  exact old.keep (loc.symm.trans eq.symm) rad tape step

theorem Covers.after {j : ℕ} (rep : u.Repaired J j) :
    (L.store u j).Covers A P ((u.note j).write A J) := by
  intro x mem
  by_cases same : (x.1,x.2.1) = (u.data.route,j)
  · obtain ⟨loc,lvl⟩ := Prod.mk.inj same
    refine ⟨⟨u.data,r,u.domain,u.patch j⟩,?_,loc.symm,?_⟩
    · rw [store,same,Function.update_self]
    · rw [lvl]
      exact rep.history x mem loc lvl
  · have eq (a : Route) : (J.register a).failures = J.failures := by
      induction a with
      | nil => rfl
      | cons _ _ ih => exact ih
    change x ∈ insert (u.data.report A r j) (J.register u.data.route).failures at mem
    rw [eq] at mem
    have old : x ∈ J.failures := (mem_insert.mp mem).resolve_left (by
      intro hx
      subst x
      exact same rfl)
    obtain ⟨d,get,loc,banned⟩ := h x old
    exact ⟨d,by rw [store,Function.update_of_ne same]; exact get,loc,banned⟩

end Shelf
end Polylog.Fund

/-! A cache implementation can be checked without any reference to
a proof journal. Its state invariant uses only the last receipt for
each route and level. -/
namespace Polylog.Fund
open Work Shared Polylog.Units
variable {V S : Type} [LinearOrder V]

namespace Visit
variable {A : Scale} {P : Plan V} {r : Request V} (u : Visit A P r)

structure Local (L : Shelf V) : Prop where
  paths : Sheet.Paths u.ready
  grow : r.Y ⊆ u.domain
  legal : Net.Legal P.G P.B u.domain u.tree
  current : u.tree.model P.G P.B u.domain 1 r.d
  follows : L.Follows u

variable {u}
theorem Local.checked {L : Shelf V} {J : Journal} (v : u.Local L) (cover : L.Covers A P J) :
    u.Valid J := ⟨v.paths,v.grow,v.legal,v.current,fun j a => cover.prior v.follows j a⟩

end Visit

structure Notebook (S : Type) (A : Scale) (P : Plan V) where
  start : S
  inv : Shelf V → S → Prop
  tree : S → Net V
  lookup : S → RootPoint V → Address V → (r : Request V) → Option (Visit A P r)
  save : S → RootPoint V → Address V → (r : Request V) → Visit A P r → ℕ → Net V → S

namespace Notebook
variable {A : Scale} {P : Plan V} (D : Notebook S A P)

def registry : Registry (Shelf V × S) A P where
  start := (Shelf.empty,D.start)
  inv J z := z.1.Covers A P J ∧ D.inv z.1 z.2
  tree z := D.tree z.2
  lookup z := D.lookup z.2
  save z x a r u j t := (z.1.store u j,D.save z.2 x a r u j t)

variable [Fintype V] (G : Graph V) [DecidableRel G.hard] (b k : ℕ)
    (d : Notebook S (chooseScale G.verts.card b) (Machine.plan G b k))

def reached (L : Shelf V) (s : S) (x : RootPoint V) (a : Address V) (r : Request V) :=
  d.inv L s ∧ (Provider.atBudget G b k d.registry.provider).query G k
    (Journal.start,(L,s)) = some x ∧
  Reader.Reach (Machine.plan G b k) (d.registry.provider.read (L,s) x)
    (Store.root G b k x) a r ∧ ¬r.small

structure Valid : Prop where
  initial : d.inv Shelf.empty d.start
  root : ∀ L s, d.inv L s → Net.Legal G (k / den G) G.verts (d.tree s)
  visit : ∀ L s x a r, reached G b k d L s x a r →
    ∃ u, d.lookup s x a r = some u ∧ u.Local L
  persist : ∀ L s x a r, reached G b k d L s x a r →
    ∀ u, d.lookup s x a r = some u → u.Local L → ∀ j, u.blocked j →
      Net.Step G (k / den G) u.domain u.tree u.domain (u.patch j) →
      d.inv (L.store u j) (d.save s x a r u j (u.patch j))

attribute [local irreducible] Shared.LP.Model.run

theorem checked (ok : Valid G b k d) : Registry.Valid G b k d.registry := by
  refine ⟨⟨Shelf.init _ _,ok.initial⟩,fun _ z h => ok.root z.1 z.2 h.2,?_,?_⟩
  · rintro J ⟨L,s⟩ x a r ⟨hs,q,path,large⟩
    obtain ⟨u,hit,v⟩ := ok.visit L s x a r ⟨hs.2,q,path,large⟩
    exact ⟨u,hit,v.checked hs.1⟩
  · rintro J ⟨L,s⟩ x a r ⟨hs,q,path,large⟩ u hit _ j bad rep
    have rq : reached G b k d L s x a r := ⟨hs.2,q,path,large⟩
    obtain ⟨u',hit',v⟩ := ok.visit L s x a r rq
    change d.lookup s x a r = some u at hit
    obtain rfl := Option.some.inj (hit.symm.trans hit')
    exact ⟨hs.1.after rep,ok.persist L s x a r rq u hit v j bad rep.step⟩

end Notebook
end Polylog.Fund
