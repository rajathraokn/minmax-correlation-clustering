import Polylog.CanvasRun

/-! Use the vertex list itself as the clock. Each operation ignores the individual vertex and keeps only the common environment and the previous accumulator. -/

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
noncomputable def act (f : Word → Word) (w : Word) := stroke f (items w) (accum w)

noncomputable def act_machine {f : Word → Word} (m : PolyComputes f) : PolyComputes (act f) :=
  stroke_machine m items_computes accum_computes

theorem act_eq (f : Word → Word) (env x w : Word) :
    act f (pack env x w) = stroke f env w := by
  rw [act,items_pack,accum_pack]

theorem act_fold (f : Word → Word) (env : Word) (xs : List Word) (w : Word) :
    xs.foldl (operation (act f) env) w = (stroke f env)^[xs.length] w := by
  induction xs generalizing w with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons,ih,List.length_cons,Function.iterate_succ_apply]
    exact congrArg ((stroke f env)^[l.length]) (act_eq f env x w)
end

/-! A transition into a request can overshoot the allowance for live states. Apply the step polynomial once to that allowance, including the immutable environment. Every later transition preserves the request. -/

section
open Polynomial (X)

noncomputable def capacity (p : Polynomial ℕ) := liveCost + p.comp (2*X+liveCost+2)

noncomputable def storage (p : Polynomial ℕ) := 4*X + capacity p + 2

theorem capacity_eq (p : Polynomial ℕ) (n : ℕ) :
    (capacity p).eval n = liveCost.eval n + p.eval (2*n+liveCost.eval n+2) := by
  simp only [capacity,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_comp]

theorem storage_eq (p : Polynomial ℕ) (n : ℕ) :
    (storage p).eval n = 4*n+(capacity p).eval n+2 := by
  simp only [storage,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]

variable {f : Word → Word} (m : PolyComputes (act f)) {env init : Word} {N n : ℕ}

theorem one_more (ctx : env.length ≤ N) {w : Word} (size : w.length ≤ liveCost.eval N) :
    (stroke f env w).length ≤ (capacity m.lengthPolynomial).eval N := by
  rw [capacity_eq,← act_eq f env [] w]
  have len : (pack env [] w).length ≤ 2*N+liveCost.eval N+2 := by
    rw [length_pack,List.length_nil]
    omega
  exact ((m.length_bound _).trans (polynomial_monotone m.lengthPolynomial len)).trans
    (Nat.le_add_left _ _)

theorem all_steps (ctx : env.length ≤ N) (first : init.head?.getD false = false)
    (live : ∀ i ≤ n, ((stroke f env)^[i] init).head?.getD false = false →
      ((stroke f env)^[i] init).length ≤ liveCost.eval N) (i : ℕ) (le : i ≤ n) :
    ((stroke f env)^[i] init).length ≤ (capacity m.lengthPolynomial).eval N := by
  induction i with
  | zero =>
    rw [capacity_eq]
    exact (live 0 le first).trans (Nat.le_add_right ..)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases e : ((stroke f env)^[i] init).head?.getD false with
    | true => rw [stroke_stop f env e]; exact ih (by omega)
    | false => exact one_more m ctx (live i (by omega) e)
end

/-! The subordinate fold runs for the exact number of candidates. Its space polynomial depends only on the chosen move machine, with no advice from the input or the reference solver. -/

section
variable {f : Word → Word} (m : PolyComputes (act f))

noncomputable def repeatSteps (clock env init : Word) :=
  WordList.Fold.run (act f) (storage m.lengthPolynomial) (pack clock env init)

noncomputable def repeat_machine {a b d : Word → Word} (clock : PolyComputes a)
    (env : PolyComputes b) (init : PolyComputes d) :
    PolyComputes (fun z => repeatSteps m (a z) (b z) (d z)) :=
  after (pack_computes clock env init)
    (WordList.Fold.run_computes m (storage m.lengthPolynomial))

theorem repeat_eq (xs : List Word) (env init : Word)
    (first : init.head?.getD false = false)
    (live : ∀ i ≤ xs.length, ((stroke f env)^[i] init).head?.getD false = false →
      ((stroke f env)^[i] init).length ≤
        liveCost.eval (pack (WordList.encode xs) env init).length) :
    repeatSteps m (WordList.encode xs) env init = (stroke f env)^[xs.length] init := by
  let N := (pack (WordList.encode xs) env init).length
  have ctx : env.length ≤ N := by unfold N; rw [length_pack]; omega
  have clock : (WordList.encode xs).length ≤ N := by unfold N; rw [length_pack]; omega
  rw [repeatSteps,WordList.Fold.run_encode _ _ _ _ _ ((capacity m.lengthPolynomial).eval N)]
  · exact act_fold _ _ _ _
  · intro j
    rw [act_fold]
    exact all_steps m ctx first live _ (by rw [List.length_take]; exact Nat.min_le_right ..)
  · rw [storage_eq]
    change 2*(WordList.encode xs).length+2*env.length+(capacity m.lengthPolynomial).eval N+2 ≤
      4*N+(capacity m.lengthPolynomial).eval N+2
    omega
end

end Polylog.Exact.ReadBits
