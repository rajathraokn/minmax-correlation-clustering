import Polylog.ThresholdRun

/-! The first equal label must also lie in the child domain. The ambient vector remains addressable outside that domain. -/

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
noncomputable def matchesLabel (w : Word) :=
  let env := extractPrefix w
  let u := discardPrefix w
  listed (items env) u && Agree.test (pairBits (cellAt u (context env),accum env))

noncomputable def matchesLabel_machine : PolyComputes (fun w => [matchesLabel w]) :=
  let e := extractPrefix_computes
  let u := discardPrefix_computes
  let l := cellAt_machine u (after e context_computes)
  let eq := after (l.pair (after e accum_computes)) Agree.machine
  and_machine (listed_machine (after e items_computes) u) eq

theorem matchesLabel_eq {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    (full : G.verts = Finset.univ) (X : Finset V) (f : V → ℕ) (u : V) (k : ℕ) :
    matchesLabel (pairBits (pack (setKey node X) (LabelBits.vector G f) k.bits,node u)) =
      decide (u ∈ X ∧ f u = k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [matchesLabel,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,listed_eq,cellAt_eq full,Agree.pair,Bool.and_eq_true,decide_eq_true_eq,bits_injection.eq_iff]
end

/-! The representative rule is a first-match scan, with the original vertex as the fallback. Preserve the presence flag even for the empty vertex code. -/

section
theorem matchFirst {V : Type} [DecidableEq V] (X : Finset V) (f : V → ℕ) (k : ℕ)
    (order : List V) :
    order.find? (fun u => decide (u ∈ X ∧ f u = k)) = Fund.first X f k order := by
  induction order with
  | nil => rfl
  | cons u order ih =>
    simp only [List.find?_cons,Fund.first,ih]
    by_cases h : u ∈ X ∧ f u = k <;> simp [h]

def useDefault (result fallback : Word) :=
  if result.head?.getD false then result.tail else fallback

noncomputable def useDefault_machine {a b : Word → Word} (r : PolyComputes a) (d : PolyComputes b) :
    PolyComputes (fun w => useDefault (a w) (b w)) :=
  (after r head_computes).cond (after r WordOperations.tail_computes) d

theorem useDefault_eq {V : Type} (c : V → Word) (result : Option V) (v : V) :
    useDefault (optionEncode (result.map c)) (c v) = c (result.getD v) := by
  cases result <;> rfl
end

/-! The scan works on any order. It also recovers old representatives for vertices outside the original parent domain. -/

section
noncomputable def witness (order domain labels v : Word) :=
  let env := pack domain labels (cellAt v labels)
  useDefault (firstCode matchesLabel env order) v

noncomputable def witness_machine {a b d e : Word → Word} (order : PolyComputes a)
    (dom : PolyComputes b) (labels : PolyComputes d) (v : PolyComputes e) :
    PolyComputes (fun w => witness (a w) (b w) (d w) (e w)) :=
  let env := pack_computes dom labels (cellAt_machine v labels)
  useDefault_machine (firstCode_machine matchesLabel_machine env order) v

theorem witness_eq {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    (full : G.verts = Finset.univ) (X : Finset V) (f : V → ℕ) (order : List V) (v : V) :
    witness (listKey node order) (setKey node X) (LabelBits.vector G f) (node v) =
      node (rep order X f v) := by
  dsimp only [witness]
  rw [cellAt_eq full,firstCode_eq node order (fun u => decide (u ∈ X ∧ f u = f v))
    (fun u _ => matchesLabel_eq full X f u (f v)),matchFirst,useDefault_eq,rep]
end

end Polylog.Exact.RadialBits
