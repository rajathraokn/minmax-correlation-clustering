import Polylog.LevelSize

/-! Every stored first-hit index is bounded by the horizon. Count a presence bit even for a horizon of zero. -/
namespace Polylog.Exact.LevelBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open JointBits (metric project project_machine project_eq)
open MarkBits (timeWord crossing columns)
open WordList.Fold

open ScaleInput (bagBound set_size)

theorem index_length {n : ℕ} (p : ℕ → Bool) :
    (timeWord ((List.range (n+1)).find? p)).length ≤ n+1 := by
  cases h : (List.range (n+1)).find? p with
  | none => exact Nat.zero_le _
  | some i =>
    have bound := ((MarkBits.found_at p n i).mp h).1
    change (true :: i.bits).length ≤ n+1
    rw [List.length_cons]
    apply Nat.succ_le_succ
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact bound.trans_lt Nat.lt_two_pow_self

open Anchor Fund
variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)
attribute [local irreducible] Model.run jointAnswer

theorem hits_length :
    (hitWord S t p).length ≤ bagBound (Fintype.card V) (S.N+1) := by
  unfold hitWord
  apply set_size _ _ (Finset.card_le_univ _)
  intro v _
  exact index_length _

end Polylog.Exact.LevelBits
