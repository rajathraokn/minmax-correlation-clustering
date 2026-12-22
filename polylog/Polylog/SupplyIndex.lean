import Polylog.SupplySlice

/-! The route epoch uses the beginning of the original tape as its origin. Only the final observation contributes a cardinality term. -/
namespace Polylog.Exact.SupplyBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open Fund.Packed (mask capture point entryWord arrayWord bufferWord)
open TrackBits (frame settings rawParams makeParams makeParams_machine)
open LevelBits (initial initial_eq initial_machine finalWord finalWord_eq finalWord_machine)
open EpochBits (delta delta_eq delta_machine mark mark_eq mark_machine ratio ratio_eq ratio_machine)
open JointBits (metric scale scale_eq scale_machine)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def indexOf (cfg start stop : Word) :=
  let b := items cfg
  let d := delta b (context cfg) (accum cfg)
  let a := mark d b start (BinaryRational.encode 0)
  let e := mark d b (extractPrefix stop) (card (discardPrefix stop))
  EventBits.elapsed e a

noncomputable def indexOf_machine {a b d : Word → Word}
    (cfg : PolyComputes a) (start : PolyComputes b) (stop : PolyComputes d) :
    PolyComputes (fun x => indexOf (a x) (b x) (d x)) :=
  let mass := after cfg items_computes
  let gap := delta_machine mass (after cfg context_computes) (after cfg accum_computes)
  let s := mark_machine gap mass start (const_computes (BinaryRational.encode 0))
  let t := mark_machine gap mass (first stop) (after (second stop) card_machine)
  EventBits.elapsed_machine t s

noncomputable def stampIndex (xs cfg buf : Word) :=
  let rs := discardPrefix buf
  let firstPrice := extractPrefix (discardPrefix (initial rs))
  let last := TrackBits.readObs (pairBits (xs,finalWord rs))
  indexOf cfg firstPrice last

noncomputable def stampIndex_machine {a b d : Word → Word}
    (xs : PolyComputes a) (cfg : PolyComputes b) (buf : PolyComputes d) :
    PolyComputes (fun x => stampIndex (a x) (b x) (d x)) :=
  let rs := second buf
  let start := first (second (after rs initial_machine))
  let last := after (xs.pair (after rs finalWord_machine)) TrackBits.readObs_machine
  indexOf_machine cfg start last

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (t : Tape V)

theorem stampIndex_eq (b : ℕ) (z : ℚ) (L : ℕ) :
    let d := Motion.allowance b z L
    stampIndex (setKey c Finset.univ) (settings b z L) (bufferWord (capture t)) =
      (Motion.stamp d b (t.clock t.N) (t.Y t.N).card - Motion.stamp d b (t.clock 0) 0).bits := by
  simp only [stampIndex,TrackBits.buffer_entries,initial_eq,finalWord_eq,TrackBits.readObs_eq]
  simp only [row_eq,discardPrefix_pairBits,extractPrefix_pairBits,indexOf,TrackBits.settings,items_pack,context_pack,
    accum_pack,delta_eq,EpochBits.observation,card_eq]
  have zero := mark_eq (Motion.allowance b z L) b (t.clock 0) 0
  rw [Nat.cast_zero] at zero
  rw [zero,mark_eq,EventBits.elapsed,BinaryArithmetic.value_bits,BinaryArithmetic.value_bits]

end Polylog.Exact.SupplyBits
