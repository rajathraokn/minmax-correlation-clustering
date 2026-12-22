import Polylog.EventDrop

/-! The age of an observation is just the horizon minus its local index. The current log length cancels, including for clamped times. -/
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

open BinaryArithmetic (value value_bits)

def elapsed (n i : Word) := (value n - value i).bits

noncomputable def elapsed_machine {a b : Word → Word} (n : PolyComputes a) (i : PolyComputes b) :
    PolyComputes (fun x => elapsed (a x) (b x)) := NatOps.sub n i

noncomputable def past (w n i : Word) := TrackBits.slice (elapsed n i) w

noncomputable def past_machine {a b d : Word → Word}
    (w : PolyComputes a) (n : PolyComputes b) (i : PolyComputes d) :
    PolyComputes (fun x => past (a x) (b x) (d x)) :=
  TrackBits.slice_machine (elapsed_machine n i) w

variable {V : Type} [LinearOrder V] (c : V → Word) (l : EventLog V) (n i : ℕ)

theorem past_eq :
    past (journal c l) n.bits i.bits = journal c (l.drop (n-i)) := by
  rw [past,elapsed,value_bits,value_bits,journal,listKey,drop_eq,journal,listKey,List.map_drop]

theorem read_eq (time : n ≤ l.length) (k : Owner) (Y : Finset V) :
    readLatest (setKey c Y) (owner k) (past (journal c l) n.bits i.bits) =
      chunk c Y (l.read (l.length-n+i) k) := by
  rw [past_eq,readLatest_eq,EventLog.read,show l.length-(l.length-n+i) = n-i by omega]

end Polylog.Exact.EventBits
