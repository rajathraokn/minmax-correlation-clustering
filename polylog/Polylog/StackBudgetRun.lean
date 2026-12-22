import Polylog.ReplyRun

/-! The self-delimiting list uses exactly two bits of overhead per element. A job and a saved reply can each be charged the same allowance of four times the maximum data width plus four bits. -/

namespace Polylog.Exact.ReplyBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)

section
variable {J A : Type} (job : J → Word) (ans : A → Word)
    (legal : J → A → Prop) (b : ℕ)

def Width := ∀ j a, legal j a → (job j).length ≤ b ∧ (ans a).length ≤ b

variable {job ans legal b}

theorem stack_size (width : Width job ans legal b) (l : List (Dialogue.Frame J A))
    (ok : ∀ p ∈ l, Dialogue.Fits legal p) :
    (listKey (frame job ans) l).length ≤
      (l.length + (l.map (fun p => p.2.length)).sum) * (4*b+4) := by
  induction l with
  | nil => simp [listKey,WordList.encode]
  | cons p l ih =>
    obtain ⟨⟨a,good⟩,h⟩ := ok p List.mem_cons_self
    have head := (width _ _ good).1
    have hist : (listKey ans p.2).length ≤ bagBound p.2.length b := by
      refine ExtentBits.list_size ans p.2 le_rfl (fun x hx => ?_)
      obtain ⟨j,hj⟩ := h x hx
      exact (width j x hj).2
    have rest := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
    change (WordList.cons (frame job ans p) (listKey (frame job ans) l)).length ≤ _
    rw [WordList.length_cons,frame,pairBits_length,List.length_cons,List.map_cons,List.sum_cons]
    have eq : (l.length+1+(p.2.length + (l.map (fun q => q.2.length)).sum)) * (4*b+4) =
        (l.length + (l.map (fun q => q.2.length)).sum) * (4*b+4) +
          (4*b+4) + 2*bagBound p.2.length b := by unfold bagBound; ring
    rw [eq]
    dsimp only
    omega

theorem state_size (width : Width job ans legal b) {F : J → Read J A A}
    {s : Dialogue.State J A} {z : A} {n : ℕ} (p : Ready F legal s z n)
    (out : (ans z).length ≤ b) (count : Dialogue.cells s ≤ 1+b) :
    (state job ans s).length ≤ (1+b)*(4*b+4)+1 := by
  cases s with
  | inl a =>
    cases p
    have le : b ≤ (1+b)*(4*b+4) :=
      (show b ≤ 4*b+4 by omega).trans (Nat.le_mul_of_pos_left _ (show 0 < 1+b by omega))
    exact Nat.succ_le_succ (out.trans le)
  | inr l =>
    exact Nat.succ_le_succ ((stack_size width l p.fits).trans (Nat.mul_le_mul_right _ count))
end

/-! One unary argument covers the number of replay steps and the maximum width of either a job or a reply. The counter for storage is generated internally by a fixed quadratic. -/

section
open WordList.Fold

noncomputable def allocation : Polynomial ℕ :=
  (Polynomial.C 1 + Polynomial.X) * (Polynomial.C 4 * Polynomial.X + Polynomial.C 4) + Polynomial.C 1

theorem allocation_eq (n : ℕ) : allocation.eval n = (1+n)*(4*n+4)+1 := by
  simp only [allocation,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]

def initialWord (j : Word) := true :: WordList.cons (pairBits (j,[])) []

noncomputable def initial_machine {j : Word → Word} (m : PolyComputes j) :
    PolyComputes (fun x => initialWord (j x)) :=
  Compile.prepend true (WordList.cons_computes (m.pair (const_computes [])) (const_computes []))

noncomputable def execute (f : Word → Word) (c j : Word) :=
  let slots := (PolynomialCounter.choose allocation).word c
  (BoundedIteration.run (advance f) (pack c slots (initialWord j))).tail

noncomputable def execute_machine {f c j : Word → Word} (m : PolyComputes f)
    (time : PolyComputes c) (job : PolyComputes j) :
    PolyComputes (fun x => execute f (c x) (j x)) :=
  let space := after time (PolynomialCounter.choose allocation).computes
  let src := pack_computes time space (initial_machine job)
  let steps := after src (BoundedIteration.run_computes (advance_machine m))
  let result := after steps WordOperations.tail_computes
  result
end

/-! Simulate only reached prefixes. The terminal state is absorbing and carries the full answer. No extra bound is assumed for words produced on malformed frames. -/

section
variable {J A : Type} {job : J → Word} {ans : A → Word}
    {F : J → Read J A A} {legal : J → A → Prop} {f : Word → Word}
    {j : J} {z : A} {n : ℕ}

theorem prefix_size (ok : Implements job ans F legal f) (good : legal j z)
    (p : Covers F legal (F j) z n) (c : Word) (width : Width job ans legal c.length)
    (i : ℕ) (le : i ≤ c.length) :
    ((advance f)^[i] (initialWord (job j))).length ≤
      ((PolynomialCounter.choose allocation).word c).length := by
  obtain ⟨_,_,cert⟩ := p
  have ready := Dialogue.initial good cert
  change ((advance f)^[i] (state job ans (Dialogue.start j))).length ≤ _
  rw [advance_many ok ready,PolynomialCounter.word_length,allocation_eq]
  have count := (Dialogue.cells_run F j i).trans (Nat.add_le_add_left le 1)
  exact state_size width (ready.iterate i) (width j z good).2 count

theorem execute_eq (ok : Implements job ans F legal f) (good : legal j z)
    (p : Covers F legal (F j) z n) (c : Word) (width : Width job ans legal c.length)
    (time : 2*n+1 ≤ c.length) :
    execute f c (job j) = ans z := by
  have loop := BoundedIteration.run_eq (advance f) c
    ((PolynomialCounter.choose allocation).word c) (initialWord (job j))
    (prefix_size ok good p c width)
  exact (congrArg List.tail loop).trans (congrArg List.tail (final_eq ok good p time))
end

end Polylog.Exact.ReplyBits
