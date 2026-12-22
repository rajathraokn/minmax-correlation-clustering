import Polylog.GaugeRun

/-! One keyed record per opponent suffices for both scoring and child extraction. Only the keys need be injective. -/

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

section
def board {I : Type} (key g : I → Word) (l : List I) :=
  listKey (fun i => pairBits (key i,g i)) l

structure Ready {V I : Type} [LinearOrder V] [Fintype V] (B : Bank V I)
    (y : I → V → ℚ) (key : I → Word) (l : List I) (rows : Word) : Prop where
  inj : Function.Injective key
  covers : ∀ i, i ∈ l
  contents : ∃ g : I → Word, rows = board key g l ∧ ∀ i, Represents B y i (g i)

theorem Ready.read {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I}
    {y : I → V → ℚ} {key : I → Word} {l : List I} {rows : Word}
    (ok : Ready B y key l rows) (i : I) :
    Represents B y i (ScoreBits.findRank rows (key i)) := by
  obtain ⟨g,eq,valid⟩ := ok.contents
  let src := fun j => pairBits (key j,g j)
  have read := fetch_eq src key ok.inj (fun j => extractPrefix_pairBits _ _) (ok.covers i)
  rw [eq]
  change Represents B y i (discardPrefix (fetch (key i) (listKey src l)))
  rw [read]
  dsimp only [src]
  rw [discardPrefix_pairBits]
  exact valid i
end

/-! Read each record once per vertex and retain its key. Scoring never needs to recover an opponent from an equal metric. -/

section
noncomputable def scorePair (w : Word) :=
  let env := extractPrefix w
  let row := discardPrefix w
  pairBits (extractPrefix row,
    bookRank (extractPrefix env) (discardPrefix row) (discardPrefix env))

noncomputable def scorePair_machine : PolyComputes scorePair :=
  let row := discardPrefix_computes
  let env := extractPrefix_computes
  (first row).pair (bookRank_machine (first env) (second row) (second env))

noncomputable def column (w : Word) :=
  let env := extractPrefix w
  walk scorePair (pairBits (extractPrefix env,discardPrefix w)) (discardPrefix env)

noncomputable def column_machine : PolyComputes column :=
  let e := extractPrefix_computes
  walk_machine scorePair_machine ((first e).pair discardPrefix_computes) (second e)

variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I}
    {y : I → V → ℚ} {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem column_eq (ok : Knows P env) (ready : Ready B y key l rows) (v : V) :
    column (pairBits (pairBits (env,rows),node v)) =
      rankRows key (fun i => (P.book (B.windows y)).rank i v) l := by
  obtain ⟨g,eq,valid⟩ := ready.contents
  simp only [column,extractPrefix_pairBits,discardPrefix_pairBits,eq]
  refine walk_eq l (fun i => pairBits (key i,g i))
    (fun i => pairBits (key i,((P.book (B.windows y)).rank i v).bits)) (fun i _ => ?_)
  simp only [scorePair,extractPrefix_pairBits,discardPrefix_pairBits,bookRank_eq ok (valid i)]
end

/-! Connect the rank table to the schedule on the actual active pool. The ledger bound is the only bound required on the current counters. -/

section
noncomputable def selectWindows (time ledger env rows z keys : Word) :=
  ScoreBits.allocate column time ledger (pairBits (env,rows)) (RadialBits.pool env z) keys

noncomputable def selectWindows_machine {a b d e f h : Word → Word}
    (time : PolyComputes a) (ledger : PolyComputes b) (env : PolyComputes d)
    (rows : PolyComputes e) (z : PolyComputes f) (keys : PolyComputes h) :
    PolyComputes (fun w => selectWindows (a w) (b w) (d w) (e w) (f w) (h w)) :=
  ScoreBits.allocate_machine column_machine time ledger (env.pair rows)
    (RadialBits.pool_machine env z) keys

variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem supply (ok : Knows P env) (ready : Ready B y key l rows) (Z : Finset V) :
    SuppliesRanks column (pairBits (env,rows)) key (P.pool Z) (P.book (B.windows y)).rank := by
  intro v _
  rw [column_eq ok ready]
  exact rankRows_ok ready.inj _ l ready.covers

theorem selectWindows_eq {G : Graph V} {b : ℕ} {cap s : Ledger V}
    (full : G.verts = Finset.univ) (valid : (chooseScale G.verts.card b).Valid)
    (last : LabelBits.Capped G b cap) (le : Tally.Below s cap)
    (ok : Knows P env) (ready : Ready B y key l rows) (Z : Finset V) :
    let A := chooseScale G.verts.card b
    selectWindows (ScoreBits.timing A) (LabelBits.book G s) env rows (setKey node Z)
      (listKey key l) =
      listKey (duo key Nat.bits) (P.scheduled (B.windows y) Z l s A.L A.R) := by
  dsimp only [selectWindows]
  rw [RadialBits.pool_eq ok]
  exact ScoreBits.allocate_eq full valid last le (supply ok ready Z) l
end

end Polylog.Exact.DialBits
