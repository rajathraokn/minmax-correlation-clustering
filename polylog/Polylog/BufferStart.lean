import Polylog.DomainRead

/-! Read the previous epoch directly from stored rows. No history beyond the final row is evaluated. -/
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

open Fund.Packed (capture point Entry fields_eq)

def settings (b : ℕ) (z : ℚ) (L : ℕ) :=
  pack (BinaryRational.encode b) (BinaryRational.encode z) (BinaryRational.encode L)

noncomputable def readObs (x : Word) :=
  let r := discardPrefix x
  pairBits (extractPrefix (discardPrefix r),recover (extractPrefix x) (extractPrefix r))

noncomputable def readObs_machine : PolyComputes readObs :=
  let r := discardPrefix_computes
  (first (second r)).pair (recover_machine extractPrefix_computes (first r))

noncomputable def bufferStart (x : Word) :=
  EpochBits.beginAt (pairBits (context x,walk readObs (items x) (discardPrefix (accum x))))

noncomputable def bufferStart_machine : PolyComputes bufferStart :=
  let obs := walk_machine readObs_machine items_computes (second accum_computes)
  let a := after (context_computes.pair obs) EpochBits.beginAt_machine
  a

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (t : Fund.Tape V)

def frame (i : ℕ) : Entry V := ⟨t.Y i,point (t.f i),t.clock i⟩

theorem readObs_eq (i : ℕ) :
    readObs (pairBits (setKey c Finset.univ,entryWord (frame t i))) =
      EpochBits.observation c t.clock t.Y i := by
  change readObs (pairBits (setKey c Finset.univ,pairBits (mask (t.Y i),
    pairBits (BinaryRational.encode (t.clock i),arrayWord (point (t.f i)).data)))) = _
  simp only [readObs,extractPrefix_pairBits,discardPrefix_pairBits,recover_eq,EpochBits.observation]

theorem buffer_entries :
    discardPrefix (bufferWord (capture t)) =
      listKey (fun i => entryWord (frame t i)) (List.range (t.N+1)) := by
  change discardPrefix (pairBits (Fund.Packed.rational t.error,
    UnitBox.fields ((Array.ofFn fun i : Fin (t.N+1) => frame t i.val).toList.map entryWord))) = _
  rw [discardPrefix_pairBits,fields_eq,JointBits.indexed t.N (frame t),List.map_map]
  rfl

theorem bufferStart_eq (b : ℕ) (z : ℚ) (L : ℕ) :
    bufferStart (pack (setKey c Finset.univ) (settings b z L) (bufferWord (capture t))) =
      (t.start b z L).bits := by
  simp only [bufferStart,context_pack,items_pack,accum_pack,buffer_entries]
  have obs := walk_eq (f := readObs) (c := setKey c Finset.univ) (List.range (t.N+1))
    (fun i => entryWord (frame t i)) (EpochBits.observation c t.clock t.Y)
    (fun i _ => readObs_eq c t i)
  rw [listKey,obs]
  exact EpochBits.start_eq c b z L t

end Polylog.Exact.TrackBits
