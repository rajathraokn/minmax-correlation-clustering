import Polylog.PathSlots
import Polylog.SweepEdges
import Polylog.ForestLog

namespace Polylog.Fund.Reader
open Shared Work
variable {V E : Type} [DecidableEq V] (P : Plan V) (read : Reader V E)

theorem site_depth (n : ℕ) (a : Address V) (r : Request V) (b : Address V)
    (m : b ∈ sites P read n a r) : b.length < a.length+n := by
  induction n generalizing a r with
  | zero => simp [sites] at m
  | succ n ih =>
    rw [sites] at m
    split at m
    · contradiction
    rcases List.mem_cons.mp m with rfl|child
    · omega
    split at child
    · contradiction
    obtain ⟨t,_,sub⟩ := List.mem_flatMap.mp child
    have le := ih (t::a) _ sub
    rw [List.length_cons] at le
    omega

end Polylog.Fund.Reader

namespace Polylog.Fund.Compute
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    (valid : Good G b k L) (q : query G b k L = some x)

def sweepSlots (A : Scale) (n : ℕ) :=
  2*A.rootSize^(A.cost+2) * Track.perVisit A A.fuel (2*n)

include valid q in
theorem sweep_slots :
    let A := chooseScale G.verts.card b
    let r := Store.root G b k x
    let read := Lookup.read (Lookup.pick G b k) L x
    let reads := Reader.sites (Machine.plan G b k) read r.k [] r
    (reads.map fun a => Track.perVisit A L.length a.length).sum ≤
      sweepSlots A G.verts.card := by
  let A := chooseScale G.verts.card b
  let r := Store.root G b k x
  let read := Lookup.read (Lookup.pick G b k) L x
  let reads := Reader.sites (Machine.plan G b k) read r.k [] r
  let F (a : Address V) := Track.perVisit A L.length a.length
  let cap := Track.perVisit A A.fuel (2*G.verts.card)
  have size : r.k < 2*G.verts.card := (Frame.first_size (A := A) valid.size rfl).2
  have item (a) (m : a ∈ reads) : F a ≤ cap := by
    have d := Reader.site_depth (Machine.plan G b k) read r.k [] r a m
    rw [List.length_nil,zero_add] at d
    have le := (d.trans size).le
    have len : L.length ≤ A.fuel := valid.length_lt.le
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.succ_le_succ le) _) (Nat.succ_le_succ len)
  have total (xs : List (Address V)) (inReads : ∀ a ∈ xs, a ∈ reads) :
      (xs.map F).sum ≤ xs.length * cap := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih fun i hi => inReads i (List.mem_cons_of_mem _ hi))
        (item a (inReads a (List.mem_cons_self ..)))
  exact (total reads (fun _ m => m)).trans (Nat.mul_le_mul_right _ (sweep_reads valid q r.k))

end Polylog.Fund.Compute
