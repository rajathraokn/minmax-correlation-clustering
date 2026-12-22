import Polylog.Retrieval
import Polylog.Timeline

/-! Reload every retained query directly from the one global event
list. The lookup uses the rank within the old epoch. An inner epoch
change cannot detach a query from its forest. -/
namespace Polylog.Fund.Sheet
open Shared Work Anchor Finset
variable {V : Type} [LinearOrder V] {D : Sheet V} {A : Scale} {P : Plan V}
    {r : Request V} (h : D.Ready A r P) (L : EventLog V) (j : ℕ)

def queryKey (q : Pair h (j := j)) : Owner :=
  some (D.route,j,(D.frame A).index A j (D.reading r j),
    ((base h j).pairOrder ((D.schedule A r).scene r j)).idxOf q)

def replay (i : ℕ) (p : V × V) :=
  if mem : p ∈ (base h j).pairs ((D.schedule A r).scene r j) then
    L.read (L.length-D.tape.N+i) (queryKey h j ⟨p,mem⟩)
  else .empty

def reload : Sheet V := { D with nets := replay h L }

def Loaded :=
  D.tape.N ≤ L.length ∧ ∀ j, D.active A r j → ∀ q : Pair h (j := j),
    D.nets j D.tape.N q.val = L.latest (queryKey h j q)

theorem reload_ready : (reload h L).Ready A r P := by
  exact ⟨h.path,h.align,h.feed,h.last,h.point,h.precision,h.span⟩

theorem reload_loaded (time : D.tape.N ≤ L.length) : Loaded (reload_ready h L) L := by
  refine ⟨time,?_⟩
  intro i _
  change ∀ q : Pair h (j := i), replay h L i D.tape.N q.val = L.latest (queryKey h i q)
  intro q
  rw [replay,dite_eq_left q.property,Nat.sub_add_cancel time,EventLog.last]

omit [LinearOrder V] in
theorem raw_end : (D.raw A r j).forest (D.raw A r j).N = D.nets j D.tape.N := by
  let t := D.view A r j
  have le : t.N ≤ D.tape.N := Nat.sub_le ..
  exact congrArg (D.nets j) (Nat.sub_add_cancel le)

variable [Fintype V] {j} (a : D.active A r j)

include a in
theorem forest_end (ok : Loaded h L) (q : Pair h (j := j)) :
    (selected h j).forest (selected h j).N q.val = L.latest (queryKey h j q) := by
  unfold selected
  rw [dite_eq_left a,Samples.last_forest,raw_end]
  exact ok.2 j a q

theorem query_owner (q : Pair h (j := j)) {w : ℕ} (hw : w < A.P) :
    Route.owner A (windowDigit h a q w :: D.route) = queryKey h j q :=
  Route.owner_window A D.route j _ _ _ hw

end Polylog.Fund.Sheet

namespace Polylog.Fund
open Shared Work Sheet Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {A : Scale} {P : Plan V}
    {r : Request V} {L : EventLog V}

namespace Visit
variable (u : Visit A P r)

def reload (L : EventLog V) : Visit A P r :=
  ⟨Sheet.reload u.ready L,reload_ready u.ready L,u.domain,u.tree⟩

omit [Fintype V] in
theorem reload_located (p : u.Located L) : (u.reload L).Located L :=
  ⟨p.latest,p.domain⟩

end Visit
end Polylog.Fund

namespace Polylog.Fund.EventLog
open Work Shared Shared.LP Polylog.Units Sheet Finset
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} (L : EventLog V) (x : RootPoint V)

omit [LinearOrder V] [Fintype V] in
def seed := L.origin (fun _ _ _ => .empty)

structure Running (G : Graph V) [DecidableRel G.hard] (b k : ℕ) (L : EventLog V)
    (x : RootPoint V) : Prop where
  size : 0 < G.verts.card
  positive : 0 < b
  path : L.RootOK G (k / den G)
  query : (mainModel G (k / den G) (L.latest none)).run (chooseScale G.verts.card b).meshSize =
    some x

attribute [local irreducible] Model.run
variable {L x} (h : Running G b k L x)
include h

theorem Running.live : Origin.Live G b k L.seed x := by
  refine ⟨h.size,h.positive,h.path,?_⟩
  change (mainModel G (k / den G) (L.read L.length none)).run
    (chooseScale G.verts.card b).meshSize = some x
  rw [last]
  exact h.query

def Running.visit := h.live.visit.reload L

theorem Running.located : h.visit.Located L :=
  ⟨L.last none,fun _ => rfl⟩

theorem Running.loaded : Loaded h.visit.ready L :=
  reload_loaded h.live.visit.ready L le_rfl

theorem Running.local_visit {J : Shelf V} (chain : Paths h.visit.ready)
    (link : J.Follows h.visit) : h.visit.Local J := by
  have v := h.live.start (fun _ _ _ => rfl)
  exact ⟨chain,Subset.refl _,v.legal,v.current,link⟩

theorem Running.first (empty : L = []) : h.visit.Local Shelf.empty := by
  subst L
  apply h.local_visit
  · intro j a u _
    let U := h.visit.data.raw (chooseScale G.verts.card b) (Store.root G b k x) j
    have zero : U.forest 0 u = .empty := by
      change replay h.live.visit.ready [] j (0-U.N+0) u = _
      unfold replay
      split <;> simp [EventLog.read, EventLog.latest]
    refine ⟨?_,?_⟩
    · change Net.Legal G (k / den G) (U.Y 0) (U.forest 0 u)
      rw [zero]
      exact Built.start (G := G) (B := k / den G) _
    · intro i hi
      have n : U.N ≤ 0 := Nat.sub_le 0 _
      change i < U.N at hi
      omega
  · intro j a d hit
    contradiction

end Polylog.Fund.EventLog
