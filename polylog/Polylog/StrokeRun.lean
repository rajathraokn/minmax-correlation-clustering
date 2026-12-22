import Polylog.BrushRun

/-! One transition keeps the common context outside the changing payload. Only the live domain, current ledger and unread replies enter a move. A request requires no further work. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)
open Replay (Answer)
open Replay.Matched (lastBook)
open LabelBits (answer book vector)
open ScaleInput (node node_injective)
open ProbeBits (sieve sieve_set sieve_machine)
open Replay (Side colored stamped)
open BinaryArithmetic (value value_bits)
open Replay (Move paint)
open Tally (Below)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick

section
def moveInput (env live ledger tape : Word) := pack env live (pairBits (ledger,tape))

noncomputable def move_machine {a b c d : Word → Word} (e : PolyComputes a) (l : PolyComputes b)
    (s : PolyComputes c) (t : PolyComputes d) :
    PolyComputes (fun w => moveInput (a w) (b w) (c w) (d w)) :=
  pack_computes e l (s.pair t)

noncomputable def afterMove (env state z : Word) :=
  valueWord (brush (extractPrefix env) state (extractPrefix z)) (discardPrefix z)

noncomputable def after_machine {a b c : Word → Word} (e : PolyComputes a)
    (s : PolyComputes b) (z : PolyComputes c) :
    PolyComputes (fun w => afterMove (a w) (b w) (c w)) :=
  value_machine (brush_machine (first e) s (first z)) (second z)

noncomputable def stroke (f : Word → Word) (env w : Word) :=
  let c := extractPrefix w.tail
  let input := moveInput env (items c) (discardPrefix (accum c)) (discardPrefix w.tail)
  if w.head?.getD false then w else if decide (items c = []) then w
  else continueWith (afterMove env c) (f input)

noncomputable def stroke_machine {f a b : Word → Word} (m : PolyComputes f)
    (e : PolyComputes a) (w : PolyComputes b) :
    PolyComputes (fun z => stroke f (a z) (b z)) :=
  let tail := after w WordOperations.tail_computes
  let c := first tail
  let live := after c items_computes
  let input := move_machine e live (second (after c accum_computes)) (second tail)
  let r := after input m
  let next := after_machine e c (after r WordOperations.tail_computes)
  let result := (after r head_computes).cond r next
  (after w head_computes).cond w ((after live isEmpty_computes).cond w result)
end

/-! Factor a nonempty first transition into a move and a continuation. A missing child is propagated unchanged for any remaining number of transitions. -/

section
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V)
    (f : Word → Word) (env : Word)

theorem stroke_stop {w : Word} (done : w.head?.getD false = true) :
    stroke f env w = w := by simp only [stroke,done,ite_true]

theorem stroke_empty {s : Bare.Colors V} (zero : s.live.card = 0) (t : Word) :
    stroke f env (valueWord (colors G s) t) = valueWord (colors G s) t := by
  have empty := (set_empty node s.live).mpr (Finset.card_eq_zero.mp zero)
  simp only [stroke,valueWord,List.tail_cons,extractPrefix_pairBits,colors_live,empty,
    decide_true,ite_true]
  rfl

theorem stroke_active {s : Bare.Colors V} (nonempty : s.live.card ≠ 0) (t : Word) :
    stroke f env (valueWord (colors G s) t) =
      continueWith (afterMove env (colors G s))
        (f (moveInput env (setKey node s.live) (book G s.book) t)) := by
  have ne : setKey node s.live ≠ [] :=
    fun e => nonempty (Finset.card_eq_zero.mpr ((set_empty node s.live).mp e))
  simp only [stroke,valueWord,List.tail_cons,extractPrefix_pairBits,discardPrefix_pairBits,
    colors_live,colors_book,ne,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem iterate_continue (n : ℕ) (g : Word → Word) (w : Word) :
    (stroke f env)^[n] (continueWith g w) =
      continueWith (fun z => (stroke f env)^[n] (g z)) w := by
  by_cases done : w.head?.getD false = true
  · rw [continueWith,ite_eq_left done,Function.iterate_fixed (stroke_stop f env done),
      continueWith,ite_eq_left done]
  · simp only [continueWith,done,Bool.false_eq_true,ite_false]
end

/-! The bit program is fixed. The semantic move hypothesis covers exactly the intermediate ledgers dominated by the terminal cap. Only a nonempty remaining set can invoke it. -/

section
variable {V J : Type} [LinearOrder V] [Fintype V] (G : Graph V) (job : J → Word)
    (legal : J → Replay.Answer V → Prop) (cap : Ledger V)
    (p : Move J V) (g : Rounds.Step V (Ledger V)) (f : Word → Word) (env : Word)

def Moves :=
  ∀ U, U ⊆ G.verts → U.Nonempty → ∀ s, Below (g U s).2 cap →
    Runs job (answer G) legal (p U s) (g U s) (sideWord G (g U s))
      (fun t => f (moveInput env (setKey node U) (book G s) t))

theorem after_eq {s : Bare.Colors V} (valid : stamped s)
    (names : extractPrefix env = setKey node G.verts) (a : Side V) (t : Word) :
    afterMove env (colors G s) (pairBits (sideWord G a,t)) =
      valueWord (colors G (colored s a)) t := by
  rw [afterMove,names,extractPrefix_pairBits,discardPrefix_pairBits,brush_eq G valid a]

theorem cycle_eq {s : Bare.Colors V} (ne : s.live.card ≠ 0) (n : ℕ) (t : Word) :
    (stroke f env)^[n+1] (valueWord (colors G s) t) =
      continueWith (fun z => (stroke f env)^[n] (afterMove env (colors G s) z))
        (f (moveInput env (setKey node s.live) (book G s.book) t)) := by
  rw [Function.iterate_succ_apply,stroke_active G f env ne,iterate_continue]
end

end Polylog.Exact.ReadBits
