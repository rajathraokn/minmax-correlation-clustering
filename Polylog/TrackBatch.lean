import Polylog.TrackRecord

/-! Zip the domain stream with the saved answers, retaining the final observation even on failure. -/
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

theorem zip_same {α : Type} (l : List α) (a b : α → Word) :
    WordList.Zip.run (pairBits (listKey a l,listKey b l)) =
      listKey (fun i => pairBits (a i,b i)) l := by
  rw [listKey,listKey,listKey,WordList.Zip.run_encode]
  apply congrArg WordList.encode
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.map_cons,
      List.map_cons,ih]

noncomputable def observations (seq answers : Word) :=
  let all := vertices (items (extractPrefix seq))
  walk observe all (WordList.Zip.run (pairBits (discardPrefix seq,answers)))

noncomputable def observations_machine {a b : Word → Word}
    (seq : PolyComputes a) (answers : PolyComputes b) :
    PolyComputes (fun x => observations (a x) (b x)) :=
  let all := after (after (first seq) items_computes) vertices_machine
  let entries := after ((second seq).pair answers) WordList.Zip.run_computes
  walk_machine observe_machine all entries

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

theorem observations_eq (full : G.verts = Finset.univ) :
    observations (sequenceInput S t p) (batchWord (S.batch t p)) =
      listKey (EpochBits.observation node (S.run t p).stream.clock S.Y) (List.range (S.N+1)) := by
  rw [observations,sequenceInput,extractPrefix_pairBits,discardPrefix_pairBits,common,
    items_pack,vertices_eq,full,Samples.batch,JointBits.batch_eq,zip_same]
  exact walk_eq (List.range (S.N+1))
    (fun i => pairBits (changing S t p i,answerWord (store (axes V) (S.allAnswers t p i))))
    (EpochBits.observation node (S.run t p).stream.clock S.Y) (fun i _ => observe_eq S t p i)

end Polylog.Exact.TrackBits
