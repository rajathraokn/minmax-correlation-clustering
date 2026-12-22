import Polylog.Program
import Polylog.Budget

/-! Obtain a bound directly from the final matrix at the end of one
stateful extraction. No certificate of calls or decreasing ranks. -/
namespace Polylog.Fund
open Finset Shared
variable {V : Type} {P : Plan V} {s : State V} {d : Matrix V} {f : V → ℕ}

theorem settlement (endState : Good P s 0 0)
    (out : Partition P s P.G.verts d (1/2) f)
    (size : 2*P.G.verts.card ≤ 2^P.L)
    (box : ∀ u v, 0 ≤ d u v ∧ d u v ≤ 1)
    (root : ∀ u ∈ P.G.verts, P.G.cost d u ≤ P.B)
    (hard : ∀ u ∈ P.G.verts, ∀ v ∈ P.G.verts, P.G.hard u v → d u v = 1) :
    P.G.feasible f ∧ ∀ u ∈ P.G.verts,
      P.G.load f u ≤ P.factor * P.B := by
  constructor
  · intro u hu v hv demand eq
    linarith only [hard _ hu _ hv demand,(out u hu v hv).1 eq]
  intro u hu
  have point (v) (hv : v ∈ P.G.verts) :
      (if f u = f v then P.G.neg u v else P.G.pos u v) ≤
      2*(P.G.pos u v*d u v + P.G.neg u v*(1-d u v)) +
       P.rate*(P.G.pos u v*s.score u v) := by
    have pos := P.G.pos_nn u v
    have neg := P.G.neg_nn u v
    have term := mul_nonneg pos (box u v).1
    split
    next eq =>
      have m := mul_le_mul_of_nonneg_left ((out _ hu _ hv).1 eq).le neg
      have n := mul_nonneg (Nat.cast_nonneg (α := ℚ) P.rate)
        (mul_nonneg pos (endState.nn u v))
      linarith only [term,m,n]
    next ne =>
      have pay : 1 ≤ P.rate*s.score u v := ((out _ hu _ hv).2 ne).1
      linarith only [mul_le_mul_of_nonneg_left pay pos,term,
        mul_nonneg neg (sub_nonneg.mpr (box u v).2)]
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have cost := root u hu
  have paid := mul_le_mul_of_nonneg_left (endState.total size hu)
    (Nat.cast_nonneg (α := ℚ) P.rate)
  unfold Plan.weight Plan.unitCost at paid
  unfold Plan.factor
  unfold Graph.cost at cost
  push_cast at paid ⊢
  linarith only [paid,cost]

variable [DecidableEq V]

theorem root_bound {job : Task V} {K : System V} {n : ℕ}
    (built : Built P.G P.B P.G.verts K n) (root : Root P.G P.B K d)
    (size : 2*P.G.verts.card ≤ 2^P.L)
    (run : Contract P job (reserve P.G.verts P.R) P.G.verts d (1/2)) :
    let g := (job initial).1
    P.G.feasible g ∧ ∀ u ∈ P.G.verts,
      P.G.load g u ≤ P.factor * P.B := by
  have good : Good P initial (0 + reserve P.G.verts P.R) (0 + reserve P.G.verts P.R) := by
    simpa only [zero_add] using begin_run P
  obtain ⟨last,_,part⟩ := run initial 0 0 good
  exact settlement last part size (built.basic root.1).2.1 root.2.1 root.2.2

structure Success (P : Plan V) (f : V → ℕ) : Prop where
  witness : ∃ (job : Task V) (K : System V) (n : ℕ) (d : Matrix V),
    Built P.G P.B P.G.verts K n ∧ Root P.G P.B K d ∧
    Program P job (reserve P.G.verts P.R) P.G.verts d (1/2) ∧ (job initial).1 = f

theorem Success.bound (h : Success P f) (size : 2*P.G.verts.card ≤ 2^P.L) :
    P.G.feasible f ∧ ∀ u ∈ P.G.verts,
      P.G.load f u ≤ P.factor * P.B := by
  obtain ⟨job,K,n,d,built,root,run,rfl⟩ := h.witness
  exact root_bound built root size run.sound

end Polylog.Fund


