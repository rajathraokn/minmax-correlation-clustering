import Polylog.RadialRun

/-! One opponent record holds the valid ticket range, the original strip numbers, and the final metric and averaging set. -/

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
def gauge (p count xs m a : Word) :=
  pack (pairBits (p,count)) xs (pairBits (m,a))

noncomputable def gauge_machine {a b d e f : Word → Word} (p : PolyComputes a)
    (count : PolyComputes b) (xs : PolyComputes d) (m : PolyComputes e) (anchor : PolyComputes f) :
    PolyComputes (fun w => gauge (a w) (b w) (d w) (e w) (f w)) :=
  pack_computes (p.pair count) xs (m.pair anchor)

noncomputable def coord (g v : Word) :=
  rowAvg (extractPrefix (accum g)) (discardPrefix (accum g)) v

noncomputable def coord_machine {a b : Word → Word} (g : PolyComputes a) (v : PolyComputes b) :
    PolyComputes (fun w => coord (a w) (b w)) :=
  let t := after g accum_computes
  rowAvg_machine (first t) (second t) v

structure Represents {V I : Type} [LinearOrder V] [Fintype V] (B : Bank V I)
    (y : I → V → ℚ) (i : I) (g : Word) : Prop where
  width : extractPrefix (items g) = B.P.bits
  count : discardPrefix (items g) = listKey Nat.bits (List.range B.count)
  keys : context g = setKey Nat.bits (B.available i)
  value : ∀ v, coord g (node v) = encode (y i v)

theorem gauge_ok {V I : Type} [LinearOrder V] [Fintype V] (B : Bank V I)
    (y : I → V → ℚ) (i : I) (d : V → V → ℚ) (a : Finset V)
    (val : ∀ v, y i v = Shared.avg a (d v)) :
    Represents B y i (gauge B.P.bits (listKey Nat.bits (List.range B.count))
      (setKey Nat.bits (B.available i)) (data node d) (setKey node a)) := by
  constructor
  · rw [gauge,items_pack,extractPrefix_pairBits]
  · rw [gauge,items_pack,discardPrefix_pairBits]
  · rw [gauge,context_pack]
  · intro v
    rw [coord,gauge,accum_pack,extractPrefix_pairBits,discardPrefix_pairBits,
      rowAvg_eq node node_injective,val]
end

/-! Use the unmodified coordinate in child tests and the forced-inside replacement in the potential calculation. -/

section
noncomputable def bookCoord (radial g v : Word) :=
  if (items (flagsAt radial v)).head?.getD false then encode 0 else coord g v

noncomputable def bookCoord_machine {a b c : Word → Word} (r : PolyComputes a)
    (g : PolyComputes b) (v : PolyComputes c) :
    PolyComputes (fun w => bookCoord (a w) (b w) (c w)) :=
  let mode := after (after (flagsAt_machine r v) items_computes) head_computes
  mode.cond (const_computes _) (coord_machine g v)

variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {i : I} {g env : Word} {P : Pivot V}

theorem bookCoord_eq (ok : Knows P env) (row : Represents B y i g) (v : V) :
    bookCoord env g (node v) = encode ((P.book (B.windows y)).y i v) := by
  by_cases h : P.mode v = .inside <;>
    simp [bookCoord,ok v,signs,items_pack,row.value,Windows.Pivot.book,Bank.windows,h]

omit [LinearOrder V] [Fintype V] in
theorem represents_book (P : Pivot V) (B : Bank V I) (y : I → V → ℚ) :
    P.book (B.windows y) = B.windows (fun i v => if P.mode v = .inside then 0 else y i v) :=
  rfl
end

/-! The same data implement all book ranks and the unmodified half-window test on representatives. -/

section
noncomputable def bookRank (radial g v : Word) :=
  indexOf (extractPrefix (items g)) (context g) (discardPrefix (items g)) (bookCoord radial g v)

noncomputable def bookRank_machine {a b c : Word → Word} (r : PolyComputes a)
    (g : PolyComputes b) (v : PolyComputes c) :
    PolyComputes (fun w => bookRank (a w) (b w) (c w)) :=
  let clock := after g items_computes
  indexOf_machine (first clock) (after g context_computes) (second clock) (bookCoord_machine r g v)

noncomputable def beforeHalf (g j v : Word) :=
  !(hits 1 (extractPrefix (items g)) (context g) j (coord g v))

noncomputable def beforeHalf_machine {a b c : Word → Word} (g : PolyComputes a)
    (j : PolyComputes b) (v : PolyComputes c) :
    PolyComputes (fun w => [beforeHalf (a w) (b w) (c w)]) :=
  FeeBits.not_machine (hits_machine 1 (first (after g items_computes))
    (after g context_computes) j (coord_machine g v))

variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {i : I} {g env : Word} {P : Pivot V}

theorem bookRank_eq (ok : Knows P env) (row : Represents B y i g) (v : V) :
    bookRank env g (node v) = ((P.book (B.windows y)).rank i v).bits := by
  rw [bookRank,row.width,row.keys,row.count,bookCoord_eq ok row,represents_book]
  exact indexOf_eq B (fun k u => if P.mode u = .inside then 0 else y k u) i v

theorem beforeHalf_eq (row : Represents B y i g) (j : ℕ) (v : V) :
    beforeHalf g j.bits (node v) = WindowLogic.middle (B.windows y) (i,j) v := by
  rw [beforeHalf,row.width,row.keys,row.value]
  exact middle_eq B y i j v
end

end Polylog.Exact.DialBits
