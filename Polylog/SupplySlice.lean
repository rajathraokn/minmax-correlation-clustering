import Polylog.EventLimit

/-! Recover all domains of a retained interval from one captured supplier tape. Raw rows preserve both the price and the complete distance matrix. -/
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

noncomputable def cut (xs cfg buf : Word) :=
  TrackBits.slice (TrackBits.bufferStart (pack xs cfg buf)) (discardPrefix buf)

noncomputable def cut_machine {a b d : Word → Word}
    (xs : PolyComputes a) (cfg : PolyComputes b) (buf : PolyComputes d) :
    PolyComputes (fun x => cut (a x) (b x) (d x)) :=
  TrackBits.slice_machine (after (pack_computes xs cfg buf) TrackBits.bufferStart_machine)
    (second buf)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (t : Tape V)

def rowsOf := listKey (fun i => entryWord (frame t i)) (List.range (t.N+1))

theorem cut_eq (b : ℕ) (z : ℚ) (L : ℕ) :
    cut (setKey c Finset.univ) (settings b z L) (bufferWord (capture t)) =
      rowsOf (t.epoch b z L) := by
  rw [cut,TrackBits.bufferStart_eq,TrackBits.buffer_entries,TrackBits.slice_eq _ (t.start_le b z L)]
  rfl

theorem row_eq (i : ℕ) :
    entryWord (frame t i) = pairBits (mask (t.Y i),pairBits (BinaryRational.encode (t.clock i),
      metric (fun u v => t.f i (u,v)))) := rfl

noncomputable def domainAt (x : Word) :=
  TrackBits.recover (extractPrefix x) (extractPrefix (discardPrefix x))

noncomputable def domainAt_machine : PolyComputes domainAt :=
  TrackBits.recover_machine extractPrefix_computes (first discardPrefix_computes)

theorem domainAt_eq (i : ℕ) :
    domainAt (pairBits (setKey c Finset.univ,entryWord (frame t i))) = setKey c (t.Y i) := by
  rw [domainAt,extractPrefix_pairBits,discardPrefix_pairBits,row_eq,extractPrefix_pairBits,
    TrackBits.recover_eq]

theorem domains_eq :
    walk domainAt (setKey c Finset.univ) (rowsOf t) =
      listKey (fun i => setKey c (t.Y i)) (List.range (t.N+1)) :=
  walk_eq (List.range (t.N+1)) (fun i => entryWord (frame t i))
    (fun i => setKey c (t.Y i)) (fun i _ => domainAt_eq c t i)

end Polylog.Exact.SupplyBits
