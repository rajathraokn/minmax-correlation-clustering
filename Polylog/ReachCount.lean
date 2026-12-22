import Polylog.RoutedTickets

/-! No enumeration of routes is needed. Complete any proposed finite
collection to a closed journal, then apply the weighted cache bound. -/
namespace Polylog.Work.Journal
open Finset
variable {A : Scale}

theorem register_subset (S : Journal) (a : Route) : S.routes ⊆ (S.register a).routes := by
  induction a with
  | nil => exact Subset.rfl
  | cons u a ih => exact fun _ m => mem_insert_of_mem (ih m)

theorem enclose (p : A.Valid) (R : Finset Route) (legal : ∀ a ∈ R, Route.Legal A a) :
    ∃ S : Journal, S.Valid A ∧ R ⊆ S.routes := by
  induction R using Finset.induction_on with
  | empty => exact ⟨_,init p,empty_subset _⟩
  | @insert a R _ ih =>
    obtain ⟨S,ok,sub⟩ := ih fun b mb => legal b (mem_insert_of_mem mb)
    have root := ok.closed.root
    have grow := S.register_adds (legal a (mem_insert_self ..)) root
    exact ⟨_,(grow.preserve ok).1,
      insert_subset (S.register_mem _ root) (sub.trans (S.register_subset a))⟩

theorem legal_count (p : A.Valid) (R : Finset Route) (legal : ∀ a ∈ R, Route.Legal A a) :
    R.card ≤ 2*A.rootSize^(A.cost+2) := by
  obtain ⟨S,ok,sub⟩ := enclose p R legal
  exact (card_le_card sub).trans ok.closed.cache.bound

end Polylog.Work.Journal

namespace Polylog.Fund.Compute
open Work Shared Finset Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    (valid : Good G b k L) (q : query G b k L = some x)

include valid q in
theorem reach_count (S : Finset (Address V))
    (ok : ∀ a ∈ S, ∃ r, Reach G b k L x a r ∧ ¬r.small) :
    let A := chooseScale G.verts.card b
    S.card ≤ 2*A.rootSize^(A.cost+2) := by
  classical
  let A := chooseScale G.verts.card b
  let P := Machine.plan G b k
  let Tracks (a : Address V) (w : Route) :=
    ∃ (r : Request V) (u : Visit A P r), Track G b k L x a r u ∧ u.data.route = w
  have someRoute (a) (ha : a ∈ S) : ∃ w, Tracks a w := by
    obtain ⟨r,reach,lg⟩ := ok a ha
    obtain ⟨u,h⟩ := trackAt G b k L x valid q a r reach lg
    exact ⟨_,r,u,h,rfl⟩
  let f (a) := if ha : a ∈ S then (someRoute a ha).choose else []
  have atRoute (a) (ha : a ∈ S) : Tracks a (f a) := by
    rw [show f a = (someRoute a ha).choose from dite_eq_left ha]
    exact (someRoute a ha).choose_spec
  have legal (w) (m : w ∈ S.image f) : Route.Legal A w := by
    obtain ⟨a,ma,rfl⟩ := mem_image.mp m
    obtain ⟨r,u,_,eq⟩ := atRoute a ma
    rw [← eq]
    exact u.ready.path
  apply le_trans _ (Journal.legal_count (choose_valid valid.size valid.positive) _ legal)
  apply card_le_card_of_injOn f
  · exact fun a ha => mem_image_of_mem f ha
  · intro a ha c hc eq
    obtain ⟨r,u,h,p⟩ := atRoute a ha
    obtain ⟨s,v,d,z⟩ := atRoute c hc
    exact h.route_injective d (p.trans (eq.trans z.symm))

end Polylog.Fund.Compute
