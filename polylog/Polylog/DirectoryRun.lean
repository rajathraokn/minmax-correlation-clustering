import Polylog.CatalogRun

/-! The ambient vertex list and the two joint endpoints are common to every opponent. Keep the chosen center with the list of opponents. -/

namespace Polylog.Exact.DialBits
open Compile Work Fund Anchor Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node node_injective)
open ActiveBits (atMost atMost_machine atMost_eq)
open JointBits (scale scale_eq scale_machine mul mul_eq mul_machine)
open ProbeBits (data leQ leQ_eq leQ_machine sieve sieve_machine sieve_eq sieve_set)
open QueryBits (rowAvg rowAvg_machine rowAvg_eq)
open BinaryRational (encode natWords natWords_bits natWords_computes)
open StripBits (plusQ plusQ_machine rowAt rowAt_machine rowAt_eq cheap cheap_machine cheap_eq)
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset
attribute [local irreducible] StripBits.rowAt ProbeBits.sieve
open Windows (Pivot)
open RadialBits (Knows signs flagsAt flagsAt_machine)
open ScoreBits (Ranks SuppliesRanks rankRows rankRows_ok)
attribute [local irreducible] RadialBits.flagsAt DialBits.retained
open Fund.Packed (axes)
open LevelBits (vectorWord)
open ProbeBits (matrix matrix_machine)
attribute [local irreducible] WindowBits.project StripBits.subset

section
def folder (xs cfg s y a c opp start stop : Word) :=
  pack (pack xs cfg s) (pack y a (pairBits (c,opp))) (pairBits (start,stop))

noncomputable def folder_machine {i j k l m n o p r : Word → Word}
    (xs : PolyComputes i) (cfg : PolyComputes j) (s : PolyComputes k) (y : PolyComputes l)
    (a : PolyComputes m) (c : PolyComputes n) (opp : PolyComputes o) (start : PolyComputes p)
    (stop : PolyComputes r) :
    PolyComputes (fun w => folder (i w) (j w) (k w) (l w) (m w) (n w) (o w) (p w) (r w)) :=
  pack_computes (pack_computes xs cfg s) (pack_computes y a (c.pair opp)) (start.pair stop)

noncomputable def fillOne (w : Word) :=
  let env := extractPrefix w
  let base := items env
  let pick := context env
  let k := accum pick
  let q := pairBits (extractPrefix k,ScoreBits.cellAt (discardPrefix w) (discardPrefix k))
  rawRow (items base) (context base) (accum base) (items pick) (context pick) q
    (extractPrefix (accum env)) (discardPrefix (accum env))

noncomputable def fillOne_machine : PolyComputes fillOne :=
  let env := extractPrefix_computes
  let base := after env items_computes
  let pick := after env context_computes
  let k := after pick accum_computes
  let q := (first k).pair (ScoreBits.cellAt_machine discardPrefix_computes (second k))
  let ends := after env accum_computes
  rawRow_machine (after base items_computes) (after base context_computes) (after base accum_computes)
    (after pick items_computes) (after pick context_computes) q (first ends) (second ends)
end

/-! Project both endpoints by opponent position. This only uses the position bound from the type of the index. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] (T : Table V) (F : Scene V) (c : V)

noncomputable def directory :=
  folder (setKey node (Finset.univ : Finset V)) (ranges T.slots T.H) T.s.bits
    (setKey node (F.localSet c)) (setKey node (F.A c)) (node c) (listKey node (opponents F c))
    (vectorWord (axes V) (T.path 0)) (vectorWord (axes V) (T.path T.N))

theorem fillOne_eq (i : Table.Index F c) :
    Represents (T.bank F c) (T.values F c) i
      (fillOne (pairBits (directory T F c,ordinal i))) := by
  simp only [fillOne,directory,folder,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,context_pack,accum_pack,opponent_eq F c i]
  exact rawRow_ok T F c i
end

/-! The same list supplies the identity of each opponent and the number of records to generate. The empty list produces a valid empty directory. -/

section
noncomputable def fillRows (env opp : Word) :=
  assemble fillOne env (counters opp)

noncomputable def fillRows_machine {a b : Word → Word} (env : PolyComputes a) (opp : PolyComputes b) :
    PolyComputes (fun w => fillRows (a w) (b w)) :=
  assemble_machine fillOne_machine env (after opp counters_machine)

theorem fillRows_ok {V : Type} [LinearOrder V] [Fintype V] (T : Table V) (F : Scene V)
    (c : V) :
    Ready (T.bank F c) (T.values F c) ordinal (List.finRange (opponents F c).length)
      (fillRows (directory T F c) (listKey node (opponents F c))) := by
  rw [fillRows,counters_eq]
  exact ready_of_build _ _ _ _ (fillOne_eq T F c)
end

end Polylog.Exact.DialBits
