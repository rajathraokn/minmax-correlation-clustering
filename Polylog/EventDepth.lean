import Polylog.EventReached

/-! Every legal step pays a factor of at least two in the potential. Bound the raw address bits without enumerating sibling routes. -/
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

variable {A : Scale} {a : Route}

theorem depth_cost (ok : A.Valid) (h : Route.Legal A a) :
    (Route.frame A a).Valid A ∧
    2^a.length * (Route.frame A a).D A ≤ (Frame.first A).D A := by
  induction h with
  | root =>
    refine ⟨Frame.first_valid ok,?_⟩
    simp [Route.frame]
  | @down a u _ step ih =>
    obtain ⟨next,cost⟩ := step.next ih.1
    refine ⟨next,?_⟩
    have low := ok.two.trans (ih.1.q u.level)
    have small := (Nat.mul_le_mul_left _ low).trans cost
    rw [List.length_cons,pow_succ,mul_assoc,mul_comm 2,Route.frame]
    exact (Nat.mul_le_mul_left _ small).trans ih.2

theorem depth_limit (ok : A.Valid) (h : Route.Legal A a) :
    a.length ≤ 4*A.L := by
  have pos : 0 < (Route.frame A a).D A := by
    unfold Frame.D Frame.M Frame.k
    positivity
  have stop := (Nat.le_mul_of_pos_right (2^a.length) pos).trans (depth_cost ok h).2
  have bound := (Frame.first_valid ok).bound
  rw [Frame.D,Frame.k,Frame.M,← pow_add] at stop
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp stop
  omega

def fieldBound (A : Scale) := A.L + (2*A.L)*(A.ν+150)*8 + 1

variable {F : Frame} {u : Digit}

theorem field_limit (v : F.Valid A) (d : Route.Admissible A F u) :
    u.level.bits.length ≤ fieldBound A ∧ u.outer.bits.length ≤ fieldBound A ∧
    u.inner.bits.length ≤ fieldBound A ∧ u.branch.bits.length ≤ fieldBound A := by
  have exp := (Frame.pos_iff.mp d.live).trans v.bound
  have big := v.major u.level
  have pos : 0 < F.X A u.level := lt_of_lt_of_le (by decide : 0 < 100) big.1
  have small : u.branch ≤ (F.X A u.level)^8 := by
    have h : u.branch ≤ A.P * (F.X A u.level)^2 := by have := d.branch; omega
    refine h.trans ((Nat.mul_le_mul_right _ big.2.2).trans ?_)
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right pos (by decide)
  have size : (F.X A u.level)^8 < 2^(fieldBound A) := by
    rw [Frame.X,Frame.Q,← pow_mul,← pow_mul,← mul_assoc]
    have le := Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right (A.ν+150) exp)
    exact Nat.pow_lt_pow_right (by decide) (by unfold fieldBound; omega)
  have lev := (d.level.trans v.depth).trans v.params.depth
  have lvl : u.level < 2^(fieldBound A) :=
    (show u.level ≤ fieldBound A by unfold fieldBound; omega).trans_lt Nat.lt_two_pow_self
  simp only [Nat.size_eq_bits_len,Nat.size_le]
  exact ⟨lvl,d.outer.trans size,d.inner.trans size,small.trans_lt size⟩

end Polylog.Exact.EventBits
