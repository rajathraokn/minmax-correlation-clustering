import Polylog.TrackQuota

/-! One cutoff shifts both sequences. Reuse exactly the saved LP answers for the suffix, including the final position. -/
namespace Polylog.Exact.TrackBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open Fund.Packed.Numeric (clockWords clock_machine clock_value)
open WordList.Fold

noncomputable def trimSeq (s seq : Word) :=
  pairBits (extractPrefix seq,slice s (discardPrefix seq))

noncomputable def trimSeq_machine {a b : Word → Word} (s : PolyComputes a) (seq : PolyComputes b) :
    PolyComputes (fun x => trimSeq (a x) (b x)) :=
  (first seq).pair (slice_machine s (second seq))

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

theorem trimSeq_eq {s : ℕ} (h : s ≤ S.N) :
    trimSeq s.bits (sequenceInput S t p) = sequenceInput (S.afterAt s) t p := by
  rw [trimSeq,sequenceInput,extractPrefix_pairBits,discardPrefix_pairBits,slice_eq _ h]
  rfl

omit [DecidableRel G.hard] in
theorem trimAnswers_eq {s : ℕ} (h : s ≤ S.N) :
    slice s.bits (batchWord (S.batch t p)) = batchWord ((S.afterAt s).batch t p) := by
  rw [Samples.batch,JointBits.batch_eq,slice_eq _ h,Samples.batch,JointBits.batch_eq,
    Samples.shifted_answers]
  rfl

noncomputable def trimSaved (x : Word) :=
  let s := items x
  pack s (trimSeq s (context x)) (slice s (accum x))

noncomputable def trimSaved_machine : PolyComputes trimSaved :=
  pack_computes items_computes (trimSeq_machine items_computes context_computes)
    (slice_machine items_computes accum_computes)

theorem trimSaved_eq (L : ℕ) :
    trimSaved (pack (S.offset t p L).bits (sequenceInput S t p) (batchWord (S.batch t p))) =
      pack (S.offset t p L).bits (sequenceInput (S.trim t p L) t p)
        (batchWord ((S.trim t p L).batch t p)) := by
  have h := S.offset_le t p L
  simp only [trimSaved,items_pack,context_pack,accum_pack,trimSeq_eq S t p h,trimAnswers_eq S t p h]
  rfl

end Polylog.Exact.TrackBits
