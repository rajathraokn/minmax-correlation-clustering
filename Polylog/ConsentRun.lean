import Polylog.ReceiptRun

/-! For one scheduled key, reject upper hits. Values below the lower boundary pass immediately. All other values use the representative or the vertex itself outside the live domain. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node)
open Anchor (opponents)
open DialBits (Ready ordinal ordinal_injective)
open RadialBits (Knows)
open CounterBits (domainAt domainAt_machine domainAt_eq commonData commonData_machine)
open Windows (Pivot)
open Padded (Bank)
open Replay.Matched (lastBook)
open LabelBits (answer book)
open VisitBits (desc)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick Schedule.Source.prepare
attribute [local instance] OldBits.planHard
open Fund.Sheet Anchor
open CounterBits (fields fields_machine below below_machine across across_machine)
open ProbeBits (and_machine)
attribute [local irreducible] CounterBits.below CounterBits.across RadialBits.flagsAt

section
def panelData (data order table z : Word) :=
  pack data (pairBits (order,table)) z

noncomputable def panelData_machine {a b c d : Word → Word}
    (data : PolyComputes a) (order : PolyComputes b) (table : PolyComputes c)
    (z : PolyComputes d) : PolyComputes (fun w => panelData (a w) (b w) (c w) (d w)) :=
  pack_computes data (order.pair table) z

def gateTest (hi low inside saved self : Bool) :=
  hi && (if low then (if inside then saved else self) else true)

noncomputable def gateTest_machine {a b c d e : Word → Bool}
    (hi : PolyComputes (fun w => [a w])) (low : PolyComputes (fun w => [b w]))
    (inside : PolyComputes (fun w => [c w])) (saved : PolyComputes (fun w => [d w]))
    (self : PolyComputes (fun w => [e w])) :
    PolyComputes (fun w => [gateTest (a w) (b w) (c w) (d w) (e w)]) := by
  let choice := low.cond (inside.cond saved self) (const_computes [true])
  have eq : (fun w => if b w then (if c w then [d w] else [e w]) else [true]) =
      (fun w => [if b w then (if c w then d w else e w) else true]) := by
    funext w
    by_cases h : b w = true <;> by_cases i : c w = true <;> simp [h,i]
  rw [eq] at choice
  exact and_machine hi choice
end

/-! The local test is total even when the vertex falls outside the current recursive domain. The stored labels are read using the unchanged ordinal pair. -/

section
noncomputable def perKey (w : Word) :=
  let e := extractPrefix (extractPrefix w)
  let v := discardPrefix (extractPrefix w)
  let k := discardPrefix w
  let data := items e
  let q := fields (items data) (context data) v k
  let saved := cachedAt data (extractPrefix (context e)) (discardPrefix (context e)) k v
  gateTest (CounterBits.below 2 q) (across 0 q) (listed (accum e) v) saved (CounterBits.below 1 q)

noncomputable def perKey_machine : PolyComputes (fun w => [perKey w]) :=
  let e := first extractPrefix_computes
  let v := second extractPrefix_computes
  let k := discardPrefix_computes
  let data := after e items_computes
  let q := fields_machine (after data items_computes) (after data context_computes) v k
  let mid := after e context_computes
  let saved := cachedAt_machine data (first mid) (second mid) k v
  let hi := after q (below_machine 2)
  let low := after q (across_machine 0)
  let self := after q (below_machine 1)
  gateTest_machine hi low (listed_machine (after e accum_computes) v) saved self

def savedMiddle {V I : Type} [DecidableEq V] (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V) (order : List V) (labels : I × ℕ → V → ℕ)
    (i : I × ℕ) (v : V) :=
  WindowLogic.middle (P.book W) i (rep order (P.child (P.book W) w Z i) (labels i) v)

theorem gateTest_eq (x y : ℚ) (hi inside saved self : Bool) :
    gateTest hi (decide (x ≤ y)) inside saved self =
      (hi && (decide (y < x) || if inside then saved else self)) := by
  by_cases le : x ≤ y
  · simp [gateTest,le,not_lt.mpr le]
  · simp [gateTest,le,lt_of_not_ge le]
end

/-! All the displayed comparisons are the actual half-open interval tests. No assumption on the position of a key in the schedule is needed. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} {m : ℕ}
    {B : Bank V (Fin m)} {y : Fin m → V → ℚ} {rows env table : Word} {P : Pivot V}
    {out : Replay.Matched.Table (Fin m × ℕ) V}

noncomputable def replies (env rows ks z order table : Word) :=
  panelData (commonData env rows ks z) order table z

noncomputable def replies_machine {a b c d e f : Word → Word}
    (env : PolyComputes a) (rows : PolyComputes b) (ks : PolyComputes c)
    (z : PolyComputes d) (order : PolyComputes e) (table : PolyComputes f) :
    PolyComputes (fun w => replies (a w) (b w) (c w) (d w) (e w) (f w)) :=
  panelData_machine (commonData_machine env rows ks z) order table z

theorem perKey_eq (full : G.verts = Finset.univ) (ok : Knows P env)
    (ready : Ready B y ordinal (List.finRange m) rows) (labels : WindowRecorded G out table)
    (w : List (Fin m × ℕ)) (Z : Finset V) (order : List V) (i : Fin m × ℕ) (v : V) :
    perKey (pairBits (pairBits (replies env rows (listKey (duo ordinal Nat.bits) w)
      (setKey node Z) (listKey node order) table,node v),duo ordinal Nat.bits i)) =
      WindowLogic.allow (P.book (B.windows y)) Z
        (savedMiddle P (B.windows y) w Z order out.1) v i := by
  simp only [perKey,replies,panelData,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,context_pack,accum_pack,cachedAt_eq full ok ready labels]
  simp only [commonData,items_pack,context_pack,CounterBits.upper_ok ok ready,
    CounterBits.low_ok ok ready,CounterBits.middle_ok ok ready,listed_eq,gateTest_eq,
    decide_eq_true_eq,WindowLogic.allow,savedMiddle]
end

end Polylog.Exact.ReadBits
