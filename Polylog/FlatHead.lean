import Polylog.FlatJoin

/-! One common suffix works for all future head domains, regardless of the order of expansions. -/
namespace Polylog.Exact.FlatNet
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Net Query Clause)
open ScaleInput (add add_eq)
open BinaryArithmetic
open WordList.Fold

variable {V : Type}

theorem shared_tail (T : Net V) (i start : ℕ) :
    ∃ l, ∀ Y, T.emit Y i start = Clause.base i Y :: l := by
  induction T with
  | empty => exact ⟨[],fun _ => rfl⟩
  | join old q Z child ih _ =>
    obtain ⟨l,h⟩ := ih
    let j := start + old.size
    refine ⟨l ++ .edge i j q :: child.emit Z j (j+1),?_⟩
    intro Y
    rw [Net.emit,h,List.cons_append]

variable [LinearOrder V] (c : V → Word)

theorem fresh_eq (Y : Finset V) :
    fresh (setKey c Y) = chunk c Y .empty := rfl

theorem resize_eq (T : Net V) (Y Z : Finset V) :
    resize (setKey c Z) (chunk c Y T) = chunk c Z T := by
  obtain ⟨l,h⟩ := shared_tail T 0 1
  simp only [resize,chunk,listKey,h,List.map_cons,WordList.encode,WordList.tail_cons]
  change WordList.encode [clause c (.base 0 Z)] ++ WordList.encode (l.map (clause c)) =
    WordList.encode (clause c (.base 0 Z) :: l.map (clause c))
  rw [← WordList.encode_append]
  rfl

end Polylog.Exact.FlatNet
