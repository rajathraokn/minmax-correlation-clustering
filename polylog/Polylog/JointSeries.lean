import Polylog.JointSequence

namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open Anchor Fund Work
attribute [local instance] FlatNet.formHard
open Fund.Packed (answerWord store axes batchWord)
open ScaleInput (node node_injective)

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

def common := pack (graph node G) (BinaryRational.encode B) (frozen node (t.form p))

def changing (i : ℕ) :=
  pairBits (setKey node (S.Y i),listKey (packet node (duo node node) (t.form p)
    (S.Y i) (S.nets t F i)) (t.pairOrder F))

def sequenceInput :=
  pairBits (common t p,listKey (changing S t p) (List.range (S.N+1)))

theorem expandInput_eq (i : ℕ) :
    expandInput (pairBits (common t p,changing S t p i)) =
      source node (duo node node) (t.form p) (S.Y i) (t.pairOrder F) (S.nets t F i) := by
  simp only [expandInput,extractPrefix_pairBits,discardPrefix_pairBits,common,changing,
    items_pack,context_pack,accum_pack]
  rfl

theorem series_eq {g : Word → Word}
    (ok : ∀ i ≤ S.N, g (source node (duo node node) (t.form p)
      (S.Y i) (t.pairOrder F) (S.nets t F i)) = answerWord (store (axes V) (S.allAnswers t p i))) :
    series g (sequenceInput S t p) = batchWord (S.batch t p) := by
  rw [series,sequenceInput,extractPrefix_pairBits,discardPrefix_pairBits,Samples.batch,batch_eq]
  refine walk_eq (List.range (S.N+1)) (changing S t p)
    (fun i => answerWord (store (axes V) (S.allAnswers t p i))) ?_
  intro i hi
  rw [Function.comp_apply,expandInput_eq]
  exact ok i (Nat.le_of_lt_succ (List.mem_range.mp hi))

end Polylog.Exact.JointBits
