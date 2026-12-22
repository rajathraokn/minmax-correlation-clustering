import Polylog.EventDepth

/-! An old step inherits the owner exactly. A new owner stores the parent route and a single triple, so it pays at most one copy of that route. -/
namespace Polylog.Exact.EventBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open FlatNet (chunk fresh resize)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

open ScaleInput (bagBound)
variable {A : Scale} {a : Route}

def routeLimit (A : Scale) := bagBound (4*A.L) (7*fieldBound A+3)
def ownerLimit (A : Scale) := 2*routeLimit A+5*fieldBound A+4

theorem digits_size (ok : A.Valid) (h : Route.Legal A a) :
    ∀ d ∈ a, (digit d).length ≤ 7*fieldBound A+3 := by
  induction h with
  | root => simp
  | @down a u prev step ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl|old
    · obtain ⟨hl,ho,hi,hb⟩ := field_limit (depth_cost ok prev).1 step
      simp only [digit,Digit.key,triple,duo,pairBits_length]
      omega
    · exact ih d old

theorem route_size (ok : A.Valid) (h : Route.Legal A a) :
    (route a).length ≤ routeLimit A := by
  have cap := UnitBox.fields_length (L := 7*fieldBound A+3) (a.map digit) (by
    intro w m
    obtain ⟨d,mem,rfl⟩ := List.mem_map.mp m
    exact digits_size ok h d mem)
  rw [Fund.Packed.fields_eq,List.length_map] at cap
  exact cap.trans (Nat.mul_le_mul_right _ (depth_limit ok h))

theorem owner_size (ok : A.Valid) (h : Route.Legal A a) :
    (owner (Route.owner A a)).length ≤ ownerLimit A := by
  induction h with
  | root => exact Nat.zero_le _
  | @down a u prev step ih =>
    rw [Route.owner]
    split
    · exact ih
    · obtain ⟨hl,ho,_,hb⟩ := field_limit (depth_cost ok prev).1 step
      have rt := route_size ok prev
      have le : (u.branch-1)/A.P ≤ u.branch :=
        (Nat.div_le_self _ _).trans (Nat.sub_le ..)
      have key : ((u.branch-1)/A.P).bits.length ≤ fieldBound A := by
        rw [Nat.size_eq_bits_len,Nat.size_le] at hb ⊢
        exact le.trans_lt hb
      simp only [owner,List.length_cons,duo,triple,pairBits_length,ownerLimit]
      omega

end Polylog.Exact.EventBits
