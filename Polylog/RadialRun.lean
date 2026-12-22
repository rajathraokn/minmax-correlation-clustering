import Polylog.WitnessRun

/-! Cross multiplication implements all three radial tests. No sign hypothesis on the input rational is needed. -/

namespace Polylog.Exact.RadialBits
open Compile Work Fund Windows
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node node_injective)
open WordList.Find (optionEncode)
open ReadBits (firstCode firstCode_machine firstCode_eq listed listed_machine listed_eq)
open ScoreBits (cellAt cellAt_machine cellAt_eq)
open LabelBits (vector)
open ProbeBits (data leQ leQ_eq leQ_machine and_machine distance distance_eq distance_machine)
open FeeBits (not_machine)
open JointBits (scale scale_eq scale_machine)
open BinaryRational (encode)
attribute [local irreducible] WordList.mapWith WordList.Lookup.run

section
def closeOld (r x : Word) := leQ (scale 16384 x) r
def farOld (r x : Word) := leQ (scale 65531 r) (scale 327680 x)
def nearPoint (r d : Word) := !(leQ r (scale 4 d))

noncomputable def closeOld_machine {a b : Word → Word} (r : PolyComputes a) (x : PolyComputes b) :
    PolyComputes (fun w => [closeOld (a w) (b w)]) :=
  leQ_machine (scale_machine 16384 x) r

noncomputable def farOld_machine {a b : Word → Word} (r : PolyComputes a) (x : PolyComputes b) :
    PolyComputes (fun w => [farOld (a w) (b w)]) :=
  leQ_machine (scale_machine 65531 r) (scale_machine 327680 x)

noncomputable def nearPoint_machine {a b : Word → Word} (r : PolyComputes a) (d : PolyComputes b) :
    PolyComputes (fun w => [nearPoint (a w) (b w)]) :=
  not_machine (leQ_machine r (scale_machine 4 d))

theorem closeOld_eq (r x : ℚ) :
    closeOld (encode r) (encode x) = decide (x ≤ r/16384) := by
  rw [closeOld,scale_eq,leQ_eq,decide_eq_decide]
  constructor <;> intro h <;> linarith only [h]

theorem farOld_eq (r x : ℚ) :
    farOld (encode r) (encode x) = decide (r/5-r/65536 ≤ x) := by
  rw [farOld,scale_eq,scale_eq,leQ_eq,decide_eq_decide]
  constructor <;> intro h <;> linarith only [h]

theorem nearPoint_eq (r d : ℚ) :
    nearPoint (encode r) (encode d) = decide (d < r/4) := by
  apply Bool.eq_iff_iff.mpr
  simp only [nearPoint,scale_eq,leQ_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,not_le]
  constructor <;> intro h <;> linarith only [h]
end

/-! The inside test has priority over the outside test. Only active free vertices can belong to a child. -/

section
def classify (flag : Bool) (r d x : Word) :=
  let yes := flag && closeOld r x
  let no := flag && !closeOld r x && farOld r x
  let active := nearPoint r d && !no
  pack [yes] [active] [active && !yes]

noncomputable def classify_machine {p : Word → Bool} {a b c : Word → Word}
    (flag : PolyComputes (fun w => [p w])) (r : PolyComputes a)
    (d : PolyComputes b) (x : PolyComputes c) :
    PolyComputes (fun w => classify (p w) (a w) (b w) (c w)) :=
  let low := closeOld_machine r x
  let yes := and_machine flag low
  let no := and_machine (and_machine flag (not_machine low)) (farOld_machine r x)
  let active := and_machine (nearPoint_machine r d) (not_machine no)
  pack_computes yes active (and_machine active (not_machine yes))

def signs {V : Type} (P : Pivot V) (v : V) :=
  pack [decide (P.mode v = .inside)] [P.active v] [P.free v]

theorem classify_eq {V : Type} (P : Pivot V) (v : V) :
    classify (P.exc v) (encode P.r) (encode (P.rad v)) (encode (P.rad (P.old v))) = signs P v := by
  cases h : P.exc v <;> by_cases low : P.rad (P.old v) ≤ P.r/16384 <;>
    by_cases high : P.r/5-P.r/65536 ≤ P.rad (P.old v) <;>
    simp [signs,classify,closeOld_eq,farOld_eq,nearPoint_eq,Pivot.active,Pivot.free,
      Pivot.mode,h,low,high]
end

/-! The radial state retains the original order, domain and label vector separately from the exception set. -/

section
def state (m c r exc order domain labels : Word) :=
  pack (pack m c r) exc (pack order domain labels)

noncomputable def state_machine {a b d e f g h : Word → Word}
    (m : PolyComputes a) (c : PolyComputes b) (r : PolyComputes d) (exc : PolyComputes e)
    (order : PolyComputes f) (dom : PolyComputes g) (labels : PolyComputes h) :
    PolyComputes (fun w => state (a w) (b w) (d w) (e w) (f w) (g w) (h w)) :=
  pack_computes (pack_computes m c r) exc (pack_computes order dom labels)

noncomputable def flagsAt (env v : Word) :=
  let loc := items env
  let old := accum env
  let repCode := witness (items old) (context old) (accum old) v
  let read := distance (items loc) (context loc)
  classify (listed (context env) v) (accum loc) (read v) (read repCode)

noncomputable def flagsAt_machine {a b : Word → Word} (env : PolyComputes a) (v : PolyComputes b) :
    PolyComputes (fun w => flagsAt (a w) (b w)) :=
  let loc := after env items_computes
  let old := after env accum_computes
  let repCode := witness_machine (after old items_computes) (after old context_computes)
    (after old accum_computes) v
  let m := after loc items_computes
  let c := after loc context_computes
  let seen := listed_machine (after env context_computes) v
  classify_machine seen (after loc accum_computes) (distance_machine m c v)
    (distance_machine m c repCode)

def Knows {V : Type} [LinearOrder V] [Fintype V] (P : Pivot V) (env : Word) : Prop :=
  ∀ v, flagsAt env (node v) = signs P v

theorem state_ok {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    (full : G.verts = Finset.univ) (P : Pivot V) (E X : Finset V) (f : V → ℕ) (order : List V)
    (exc : ∀ v, P.exc v = decide (v ∈ E)) (old : P.old = rep order X f) :
    Knows P (state (data node P.d) (node P.center) (encode P.r) (setKey node E)
      (listKey node order) (setKey node X) (LabelBits.vector G f)) := by
  intro v
  simp only [flagsAt,state,items_pack,context_pack,accum_pack,witness_eq full,
    listed_eq,← exc v,← old,ProbeBits.data,distance_eq node node_injective]
  exact classify_eq P v
end

/-! Read the pool using the active bit. No membership condition on the queried vertex is necessary for the other two bits. -/

section
noncomputable def activeTest (w : Word) :=
  (context (flagsAt (extractPrefix w) (discardPrefix w))).head?.getD false

noncomputable def activeTest_machine : PolyComputes (fun w => [activeTest w]) :=
  after (after (flagsAt_machine extractPrefix_computes discardPrefix_computes)
    context_computes) head_computes

noncomputable def pool (env z : Word) := ProbeBits.sieve activeTest env z

noncomputable def pool_machine {a b : Word → Word} (env : PolyComputes a) (z : PolyComputes b) :
    PolyComputes (fun w => pool (a w) (b w)) :=
  ProbeBits.sieve_machine activeTest_machine env z

theorem pool_eq {V : Type} [LinearOrder V] [Fintype V] {P : Pivot V} {env : Word}
    (ok : Knows P env) (Z : Finset V) :
    pool env (setKey node Z) = setKey node (P.pool Z) := by
  refine ProbeBits.sieve_set node Z (fun v => P.active v = true) (fun v _ => ?_)
  simp [activeTest,extractPrefix_pairBits,discardPrefix_pairBits,ok v,signs,context_pack]
end

end Polylog.Exact.RadialBits
