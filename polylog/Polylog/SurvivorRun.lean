import Polylog.PostRun

/-! The free vertices passing all upper tests are common to every child in this split. Compute this set once. -/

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
def common {V I : Type} (P : Pivot V) (W : Windows V I) (w : List (I × ℕ)) (Z : Finset V) :=
  Z.filter (fun v => P.free v = true ∧ W.live w v = true)

theorem child_eq {V I : Type} (P : Pivot V) (W : Windows V I)
    (w : List (I × ℕ)) (Z : Finset V) (a : I × ℕ) :
    P.child W w Z a = (common P (P.book W) w Z).filter
      (fun v => (P.book W).left a ≤ (P.book W).y a.1 v) := by
  rw [← WindowLogic.child_book P W w Z a]
  ext v
  simp [Pivot.child,common,Windows.member,and_assoc]

noncomputable def kept (w : Word) :=
  let env := extractPrefix w
  let v := discardPrefix w
  (accum (RadialBits.flagsAt (items env) v)).head?.getD false &&
    survives (pack (items env) (context env) v) (accum env)

noncomputable def kept_machine : PolyComputes (fun w => [kept w]) :=
  let e := extractPrefix_computes
  let v := discardPrefix_computes
  let r := after e items_computes
  let free := after (after (RadialBits.flagsAt_machine r v) accum_computes) head_computes
  let high := survives_machine (pack_computes r (after e context_computes) v) (after e accum_computes)
  ProbeBits.and_machine free high

variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem shared_eq (ok : Knows P env) (ready : Ready B y key l rows)
    (w : List (I × ℕ)) (Z : Finset V) :
    sieve kept (pack env rows (listKey (duo key Nat.bits) w)) (setKey node Z) =
      setKey node (common P (P.book (B.windows y)) w Z) := by
  unfold common
  refine ProbeBits.sieve_set node Z _ (fun v _ => ?_)
  simp [kept,ok v,RadialBits.signs,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,context_pack,accum_pack,survives_eq ok ready]
end

/-! A child-specific pass changes only the lower comparison. Use the original key even when several strips belong to the same opponent. -/

section
noncomputable def lowerOnly (w : Word) :=
  let env := extractPrefix w
  across 0 (fields (items env) (context env) (discardPrefix w) (accum env))

noncomputable def lowerOnly_machine : PolyComputes (fun w => [lowerOnly w]) :=
  let e := extractPrefix_computes
  let f := fields_machine (after e items_computes) (after e context_computes)
    discardPrefix_computes (after e accum_computes)
  let m := after f (across_machine 0)
  m

noncomputable def childSet (env rows shared a : Word) :=
  sieve lowerOnly (pack env rows a) shared

noncomputable def childSet_machine {a b c d : Word → Word}
    (env : PolyComputes a) (rows : PolyComputes b) (shared : PolyComputes c) (k : PolyComputes d) :
    PolyComputes (fun w => childSet (a w) (b w) (c w) (d w)) :=
  sieve_machine lowerOnly_machine (pack_computes env rows k) shared

variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem childSet_eq (ok : Knows P env) (ready : Ready B y key l rows)
    (w : List (I × ℕ)) (Z : Finset V) (a : I × ℕ) :
    childSet env rows (setKey node (common P (P.book (B.windows y)) w Z)) (duo key Nat.bits a) =
      setKey node (P.child (B.windows y) w Z a) := by
  rw [child_eq,childSet]
  refine ProbeBits.sieve_set node _ _ (fun v _ => ?_)
  dsimp only [lowerOnly]
  rw [extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,accum_pack]
  exact low_ok ok ready v a
end

/-! The common part of the child descriptor is independent of the selected key, so all requests and all subsequent representative lookups share it. -/

section
noncomputable def commonData (env rows ks z : Word) :=
  pack env rows (sieve kept (pack env rows ks) z)

noncomputable def commonData_machine {a b c d : Word → Word}
    (env : PolyComputes a) (rows : PolyComputes b) (ks : PolyComputes c) (z : PolyComputes d) :
    PolyComputes (fun w => commonData (a w) (b w) (c w) (d w)) :=
  pack_computes env rows (sieve_machine kept_machine (pack_computes env rows ks) z)

noncomputable def domainAt (data k : Word) :=
  childSet (items data) (context data) (accum data) k

noncomputable def domainAt_machine {a b : Word → Word} (d : PolyComputes a) (k : PolyComputes b) :
    PolyComputes (fun w => domainAt (a w) (b w)) :=
  childSet_machine (after d items_computes) (after d context_computes) (after d accum_computes) k

variable {V I : Type} [LinearOrder V] [Fintype V] {B : Bank V I} {y : I → V → ℚ}
    {key : I → Word} {l : List I} {rows env : Word} {P : Pivot V}

theorem domainAt_eq (ok : Knows P env) (ready : Ready B y key l rows)
    (w : List (I × ℕ)) (Z : Finset V) (a : I × ℕ) :
    domainAt (commonData env rows (listKey (duo key Nat.bits) w) (setKey node Z))
      (duo key Nat.bits a) = setKey node (P.child (B.windows y) w Z a) := by
  rw [domainAt,commonData,items_pack,context_pack,accum_pack,shared_eq ok ready,
    childSet_eq ok ready]
end

end Polylog.Exact.CounterBits
