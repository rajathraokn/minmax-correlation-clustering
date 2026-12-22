import Polylog.ColumnsRun

/-! The tests share the same keyed record. A query contains the radial data, the whole table, a vertex and an opponent with its strip index. -/

namespace Polylog.Exact.CounterBits
open Compile Work Fund Windows Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node)
open ReadBits (everyRow everyRow_machine everyRow_eq)
open RadialBits (Knows)
open DialBits (Ready bookRank bookRank_eq bookRank_machine bookCoord bookCoord_eq bookCoord_machine
  represents_book lower_eq upper_eq middle_eq hits hits_machine amount amount_machine)
open ProbeBits (sieve sieve_machine sieve_eq)
open ScoreBits (findRank findRank_machine)
open BinaryRational (encode)
attribute [local irreducible] WordList.mapWith WordList.Lookup.run ProbeBits.sieve
attribute [local irreducible] ScoreBits.findRank DialBits.bookCoord DialBits.bookRank

section
def fields (env rows v a : Word) := pairBits (pack env rows v,a)

noncomputable def fields_machine {a b c d : Word → Word} (r : PolyComputes a)
    (t : PolyComputes b) (v : PolyComputes c) (k : PolyComputes d) :
    PolyComputes (fun w => fields (a w) (b w) (c w) (d w)) :=
  (pack_computes r t v).pair k

noncomputable def recordAt (w : Word) :=
  findRank (context (extractPrefix w)) (extractPrefix (discardPrefix w))

noncomputable def recordAt_machine : PolyComputes recordAt :=
  findRank_machine (after extractPrefix_computes context_computes) (first discardPrefix_computes)

noncomputable def across (shift : ℚ) (w : Word) :=
  let g := recordAt w
  let e := extractPrefix w
  hits shift (extractPrefix (items g)) (context g) (discardPrefix (discardPrefix w))
    (bookCoord (items e) g (accum e))

noncomputable def across_machine (shift : ℚ) : PolyComputes (fun w => [across shift w]) :=
  let e := extractPrefix_computes
  let g := recordAt_machine
  let coord := bookCoord_machine (after e items_computes) g (after e accum_computes)
  hits_machine shift (first (after g items_computes)) (after g context_computes)
    (second discardPrefix_computes) coord

noncomputable def below (shift : ℚ) (w : Word) := !(across shift w)

noncomputable def below_machine (shift : ℚ) : PolyComputes (fun w => [below shift w]) :=
  FeeBits.not_machine (across_machine shift)
end

/-! All three cutoffs use strict rejection at the upper endpoint. The lower endpoint belongs to the interval. -/

section
variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem across_eq (ok : Knows P env) (ready : Ready B y key l rows)
    (v : V) (a : I × ℕ) (shift : ℚ) :
    across shift (fields env rows (node v) (duo key Nat.bits a)) =
      hits shift B.P.bits (setKey Nat.bits (B.available a.1)) a.2.bits
        (encode ((P.book (B.windows y)).y a.1 v)) := by
  have g := ready.read a.1
  simp only [across,recordAt,fields,duo,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,accum_pack,context_pack,g.width,g.keys,bookCoord_eq ok g]

theorem low_ok (ok : Knows P env) (ready : Ready B y key l rows) (v : V) (a : I × ℕ) :
    across 0 (fields env rows (node v) (duo key Nat.bits a)) =
      decide ((P.book (B.windows y)).left a ≤ (P.book (B.windows y)).y a.1 v) := by
  rw [across_eq ok ready,represents_book]
  exact lower_eq B (fun i u => if P.mode u = .inside then 0 else y i u) a.1 a.2 v

theorem upper_ok (ok : Knows P env) (ready : Ready B y key l rows) (v : V) (a : I × ℕ) :
    below 2 (fields env rows (node v) (duo key Nat.bits a)) =
      let W := P.book (B.windows y)
      decide (W.y a.1 v < W.left a + 3*W.width) := by
  rw [below,across_eq ok ready,represents_book]
  exact upper_eq B (fun i u => if P.mode u = .inside then 0 else y i u) a.1 a.2 v

theorem middle_ok (ok : Knows P env) (ready : Ready B y key l rows) (v : V) (a : I × ℕ) :
    below 1 (fields env rows (node v) (duo key Nat.bits a)) =
      WindowLogic.middle (P.book (B.windows y)) a v := by
  rw [below,across_eq ok ready,represents_book]
  exact middle_eq B (fun i u => if P.mode u = .inside then 0 else y i u) a.1 a.2 v
end

/-! Compare against the actual rank on every key. Out-of-range positions also give the correct Boolean result. -/

section
noncomputable def past (w : Word) :=
  let env := extractPrefix w
  ActiveBits.atMost (bookRank (items env) (recordAt w) (accum env))
    (discardPrefix (discardPrefix w))

noncomputable def past_machine : PolyComputes (fun w => [past w]) :=
  let env := extractPrefix_computes
  let rank := bookRank_machine (after env items_computes) recordAt_machine (after env accum_computes)
  ActiveBits.atMost_machine rank (second discardPrefix_computes)

variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem past_ok (ok : Knows P env) (ready : Ready B y key l rows) (v : V) (a : I × ℕ) :
    past (fields env rows (node v) (duo key Nat.bits a)) =
      WindowLogic.passed (P.book (B.windows y)) v a := by
  rw [WindowLogic.passed_eq]
  simp only [past,recordAt,fields,duo,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,accum_pack,context_pack,bookRank_eq ok (ready.read a.1),ActiveBits.atMost_eq]
end

end Polylog.Exact.CounterBits
