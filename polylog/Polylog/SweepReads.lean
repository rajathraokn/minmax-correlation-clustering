import Polylog.ReachCount
import Polylog.TicketCount

/-! Count read sites of a depth-first sweep even if all siblings were
explored after an error. Empty requests and depth-zero leaves need no
read. The route injection only needs to hold for the remaining sites. -/
namespace Polylog.Fund.Reader
open Shared Work
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

def sites : ℕ → Address V → Request V → List (Address V)
  | 0, _, _ => []
  | n+1, a, r =>
    if r.small then [] else
    a :: match read a r with
    | .error _ => []
    | .ok D => D.tickets.flatMap fun t => sites n (t::a) (D.request P t)

theorem site_suffix (n : ℕ) (a : Address V) (r : Request V) (b : Address V)
    (m : b ∈ sites P read n a r) : a <:+ b := by
  induction n generalizing a r with
  | zero => simp [sites] at m
  | succ n ih =>
    rw [sites] at m
    split at m
    · contradiction
    rcases List.mem_cons.mp m with rfl|child
    · exact List.suffix_refl _
    split at child
    · contradiction
    obtain ⟨t,_,sub⟩ := List.mem_flatMap.mp child
    exact (show a <:+ t::a from ⟨[t],rfl⟩).trans (ih _ _ sub)

theorem sites_nodup (n : ℕ) (a : Address V) (r : Request V) :
    (sites P read n a r).Nodup := by
  induction n generalizing a r with
  | zero => simp [sites]
  | succ n ih =>
    rw [sites]
    split
    · simp
    cases read a r with
    | error => simp
    | ok D =>
      apply List.nodup_cons.mpr
      constructor
      · intro m
        obtain ⟨t,_,sub⟩ := List.mem_flatMap.mp m
        have len := (site_suffix P read n (t::a) _ a sub).length_le
        simp at len
      · apply List.nodup_flatMap.mpr
        refine ⟨fun _ _ => ih _ _,?_⟩
        apply D.tickets_unique.imp
        intro t u ne b mb nb
        have l := site_suffix P read n (t::a) _ b mb
        have r' := site_suffix P read n (u::a) _ b nb
        exact ne (List.cons.inj ((List.suffix_of_suffix_length_le l r' le_rfl).eq_of_length rfl)).1

variable {P read} {root : Request V}

theorem sites_reach (n : ℕ) {a : Address V} {r : Request V}
    (path : Reach P read root a r) (b : Address V) (m : b ∈ sites P read n a r) :
    ∃ s, Reach P read root b s ∧ ¬s.small := by
  induction n generalizing a r with
  | zero => simp [sites] at m
  | succ n ih =>
    rw [sites] at m
    split at m
    · contradiction
    next large =>
      rcases List.mem_cons.mp m with rfl|child
      · exact ⟨_,path,large⟩
      cases eq : read a r with
      | error => simp [eq] at child
      | ok D =>
        rw [eq] at child
        obtain ⟨t,hit,sub⟩ := List.mem_flatMap.mp child
        exact ih (.step path large eq hit) sub

end Polylog.Fund.Reader

namespace Polylog.Fund.Compute
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    (valid : Good G b k L) (q : query G b k L = some x)

include valid q in
theorem sweep_reads (n : ℕ) :
    let A := chooseScale G.verts.card b
    let read := Lookup.read (Lookup.pick G b k) L x
    (Reader.sites (Machine.plan G b k) read n [] (Store.root G b k x)).length ≤
      2*A.rootSize^(A.cost+2) := by
  dsimp only
  rw [← List.toFinset_card_of_nodup (Reader.sites_nodup ..)]
  apply reach_count valid q
  exact fun a m => Reader.sites_reach n .start a (List.mem_toFinset.mp m)

end Polylog.Fund.Compute
