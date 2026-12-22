import Polylog.StrokeRun

/-! An outstanding request in a prefix remains outstanding in any longer run. Thus a tape valid for the intended iteration count is valid for each earlier one. -/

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
variable {V J : Type} {p : Move J V} {s : Bare.Colors V} {i n : ℕ}

theorem early_request (le : i ≤ n) {h : List (Replay.Answer V)} {j : J}
    (fail : paint p i s h = .error j) : paint p n s h = .error j := by
  induction i generalizing s h n with
  | zero => simp [paint,ret] at fail
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases empty : s.live.card = 0
      · simp [paint,empty,ret] at fail
      rw [paint,ite_eq_right empty,chain] at fail ⊢
      cases eq : p s.live s.book h with
      | error j' => rw [eq] at fail; exact fail
      | ok z =>
        rcases z with ⟨a,t⟩
        rw [eq] at fail
        exact ih (s := colored s a) (h := t) (Nat.le_of_succ_le_succ le) fail

theorem Valid.earlier {legal : J → Replay.Answer V → Prop} {h : List (Replay.Answer V)}
    (ok : Valid legal (paint p n s) h) (le : i ≤ n) : Valid legal (paint p i s) h :=
  fun u a t j cut fail => ok u a t j cut (early_request le fail)
end

/-! Compose the bit move with the remaining steps only at the actual side returned. The rest of the computation can depend on that side and its new ledger. -/

section
variable {V J : Type} [LinearOrder V] [Fintype V] {G : Graph V} {job : J → Word}
    {legal : J → Replay.Answer V → Prop} {p : Move J V}
    {f : Word → Word} {env : Word} {n : ℕ} {s t : Bare.Colors V} {a : Side V}

theorem paint_join (names : extractPrefix env = setKey node G.verts)
    (valid : stamped s) (ne : s.live.card ≠ 0)
    (firstRun : Runs job (answer G) legal (p s.live s.book) a (sideWord G a)
      (fun h => f (moveInput env (setKey node s.live) (book G s.book) h)))
    (restRun : Runs job (answer G) legal (paint p n (colored s a)) t (colors G t)
      (fun h => (stroke f env)^[n] (valueWord (colors G (colored s a)) h))) :
    Runs job (answer G) legal (paint p (n+1) s) t (colors G t)
      (fun h => (stroke f env)^[n+1] (valueWord (colors G s) h)) := by
  rw [paint,ite_eq_right ne]
  let next := fun z => (stroke f env)^[n] (afterMove env (colors G s) z)
  have tail : Runs job (answer G) legal (paint p n (colored s a)) t (colors G t)
      (fun h => next (pairBits (sideWord G a,h))) := by
    refine restRun.congr (fun h => ?_)
    dsimp only [next]
    rw [after_eq G env valid names a]
  have result := firstRun.bind (k := fun z => paint p n (colored s z)) (g := next) tail
  exact result.congr (fun h => (cycle_eq G f env ne n h).symm)
end

/-! Use one induction for correctness and for the counter invariants at every earlier iteration. The number of stages remaining controls the ledger without a separate monotonicity theorem. -/

section
variable {V J : Type} [LinearOrder V] [Fintype V] {G : Graph V} {job : J → Word}
    {legal : J → Replay.Answer V → Prop} {p : Move J V} {g : Rounds.Step V (Ledger V)}
    {f : Word → Word} {env : Word} {cap : Ledger V}

theorem paint_prefix (moves : Moves G job legal cap p g f env)
    (names : extractPrefix env = setKey node G.verts) (growth : ∀ Z s, Below s (g Z s).2)
    {i n : ℕ} (le : i ≤ n) {s : Bare.Colors V} (sub : s.live ⊆ G.verts)
    (valid : stamped s) (last : Below (Rounds.run g n s.live s.book).2 cap) :
    let t := (Bare.paint g)^[i] s
    Runs job (answer G) legal (paint p i s) t (colors G t)
      (fun h => (stroke f env)^[i] (valueWord (colors G s) h)) ∧
      stamped t ∧ t.count ≤ s.count+i ∧ Below t.book cap := by
  induction i generalizing n s with
  | zero =>
    exact ⟨pure_run job (answer G) legal s (colors G s),valid,le_rfl,
      (Tally.grows_loop g growth n s.live s.book).trans last⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      dsimp only
      by_cases zero : s.live.card = 0
      · have static : Bare.paint g s = s := by simp [Bare.paint,zero]
        rw [Function.iterate_fixed static,paint,ite_eq_left zero]
        refine ⟨?_,valid,Nat.le_add_right ..,(Tally.grows_loop g growth (n+1) s.live s.book).trans last⟩
        exact (pure_run job (answer G) legal s (colors G s)).congr
          (fun h => (Function.iterate_fixed (stroke_empty G f env zero h) (i+1)).symm)
      let a := g s.live s.book
      let t := colored s a
      have tail : Below (Rounds.run g n t.live t.book).2 cap := by
        rw [Rounds.run,ite_eq_right zero] at last
        exact last
      have firstRun := moves s.live sub (Finset.card_pos.mp (Nat.pos_of_ne_zero zero)) s.book
        ((Tally.grows_loop g growth n t.live t.book).trans tail)
      obtain ⟨restRun,ok,bound,below⟩ := ih (Nat.le_of_succ_le_succ le) (s := t)
        ((Finset.filter_subset _ s.live).trans sub) (Replay.colored_stamp valid a) tail
      have step : Bare.paint g s = t := by rw [Bare.paint,ite_eq_right zero]; rfl
      rw [Function.iterate_succ_apply,step]
      refine ⟨paint_join names valid zero firstRun restRun,ok,?_,below⟩
      have count : t.count = s.count+1 := rfl
      omega
end

end Polylog.Exact.ReadBits
