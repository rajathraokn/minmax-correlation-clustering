import Polylog.MovementFlags

/-! An absent answer supplies the zero point of the correct dimension. Its separate success bit is retained, even for an empty coordinate list. -/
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

def firstPoint (x : Word) :=
  let ans := discardPrefix x
  if ans.head?.getD false then extractPrefix ans.tail
  else walk (fun _ => BinaryRational.encode 0) [] (extractPrefix x)

noncomputable def firstPoint_machine : PolyComputes firstPoint :=
  let ans := discardPrefix_computes
  let zero := walk_machine (const_computes (BinaryRational.encode 0))
    (const_computes []) extractPrefix_computes
  (after ans head_computes).cond (first (after ans WordOperations.tail_computes)) zero

variable {I : Type} (l : List I) (k : I → Word)

def vectorWord (x : I → ℚ) := arrayWord (Fund.Packed.vector l x).data

theorem zeros :
    walk (fun _ => BinaryRational.encode 0) [] (listKey k l) = vectorWord l (fun _ => 0) := by
  rw [vectorWord,vector_eq,RationalArray.encode,List.map_map]
  exact walk_eq l k (fun _ => BinaryRational.encode 0) (fun _ _ => rfl)

theorem firstPoint_eq (z : Shared.LP.Answer I) :
    firstPoint (pairBits (listKey k l,answerWord (store l z))) =
      vectorWord l (Shared.LP.result z).1 := by
  rw [firstPoint,discardPrefix_pairBits,extractPrefix_pairBits]
  cases z with
  | none => exact zeros l k
  | some p =>
    change extractPrefix (pairBits (vectorWord l p.1,vectorWord l p.2)) = vectorWord l p.1
    rw [extractPrefix_pairBits]

theorem present (z : Shared.LP.Answer I) :
    (answerWord (store l z)).head?.getD false = z.isSome := by
  cases z <;> rfl

end Polylog.Exact.LevelBits
