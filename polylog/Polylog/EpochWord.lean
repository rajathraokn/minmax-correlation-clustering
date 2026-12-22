import Polylog.EpochRecent

/-! One pass computes all stamps from the domains and clocks and returns the actual starting index of the last epoch. -/
namespace Polylog.Exact.EpochBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (index index_machine index_eq mul mul_eq mul_machine scale scale_eq scale_machine)
open BinaryRational (floorWords floorWords_encode floorWords_computes addWords addWords_pair
  addWords_computes divWords_pair divWords_computes)
open Fund.Packed.Numeric (divide)
open WordList.Fold

noncomputable def tick (x : Word) :=
  let env := extractPrefix x
  let row := discardPrefix x
  mark (extractPrefix env) (discardPrefix env) (extractPrefix row) (card (discardPrefix row))

noncomputable def tick_machine : PolyComputes tick :=
  let e := extractPrefix_computes
  let r := discardPrefix_computes
  mark_machine (first e) (second e) (first r) (after (second r) card_machine)

noncomputable def beginAt (x : Word) :=
  let q := extractPrefix x
  let b := items q
  let d := delta b (context q) (accum q)
  recentWord (walk tick (pairBits (d,b)) (discardPrefix x))

noncomputable def beginAt_machine : PolyComputes beginAt :=
  let q := extractPrefix_computes
  let b := after q items_computes
  let d := delta_machine b (after q context_computes) (after q accum_computes)
  let m := after (walk_machine tick_machine (d.pair b) discardPrefix_computes) recentWord_machine
  m

variable {V : Type} [LinearOrder V] (c : V → Word) (price : ℕ → ℚ)
    (Y : ℕ → Finset V) (b : ℕ) (z : ℚ) (L n : ℕ)

def observation (i : ℕ) := pairBits (BinaryRational.encode (price i),setKey c (Y i))

def history :=
  pairBits (pack (BinaryRational.encode b) (BinaryRational.encode z) (BinaryRational.encode L),
    listKey (observation c price Y) (List.range (n+1)))

theorem tick_eq (i : ℕ) :
    tick (pairBits (pairBits (BinaryRational.encode (Motion.allowance b z L),
      BinaryRational.encode b),observation c price Y i)) =
      (Motion.tag price Y b z L i).bits := by
  simp only [tick,observation,extractPrefix_pairBits,discardPrefix_pairBits,card_eq,mark_eq,
    Motion.tag]

theorem beginAt_eq :
    beginAt (history c price Y b z L n) = (Motion.recent (Motion.tag price Y b z L) n).bits := by
  simp only [beginAt,history,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
    context_pack,accum_pack,delta_eq]
  rw [← recentWord_eq,stamps,listKey,listKey,List.map_map]
  exact congrArg recentWord (walk_eq _ _ _ (fun i _ => tick_eq c price Y b z L i))

theorem start_eq (t : Fund.Tape V) :
    beginAt (history c t.clock t.Y b z L t.N) = (t.start b z L).bits :=
  beginAt_eq c t.clock t.Y b z L t.N

end Polylog.Exact.EpochBits
