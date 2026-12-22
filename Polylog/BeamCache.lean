import Polylog.BeamExact
import Polylog.BoxIndex
import Mathlib.LinearAlgebra.Matrix.Array

/-! Materialize every ellipsoid iterate before reading it again.
A stable iterate ends the loop early. -/
namespace Polylog.Exact.Ellipsoid
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.Ellipsoid
open OAI.MetricKMedianRecovery.RationalLinearFeasibility

variable {n : ℕ}

def store (S : State n) : State n :=
  ⟨Matrix.ofArray S.shape.toArray S.shape.size_toArray,
    let ys := Array.ofFn S.center
    fun i => ys[i.val]'(by simp [ys])⟩

theorem store_eq (S : State n) : store S = S := by
  have eq : (fun i : Fin n => (Array.ofFn S.center)[i.val]'(by simp)) = S.center := by
    funext i
    simp
  simp only [store,Matrix.ofArray_toArray,eq]

def cycleStep (D : ℕ) (rs : List (RationalLinearFeasibility.Row n)) (S : State n) : Option (State n) :=
  match badRow rs S.center with
  | none => none
  | some r => if r.coeff = 0 then none else
    some (store ⟨rationalStepShape D S.shape r.coeff,rationalStepCenter S.shape r.coeff S.center⟩)

theorem cycleStep_eq (D : ℕ) (rs : List (RationalLinearFeasibility.Row n)) (S : State n) :
    (cycleStep D rs S).getD S = advance D rs S := by
  unfold cycleStep advance
  cases badRow rs S.center with
  | none => rfl
  | some r => by_cases h : r.coeff = 0 <;> simp [h,store_eq]

def loop (D : ℕ) (rs : List (RationalLinearFeasibility.Row n)) : ℕ → State n → State n
  | 0, S => S
  | t+1, S =>
    match cycleStep D rs S with
    | none => S
    | some U => loop D rs t U

theorem iterate_step (D : ℕ) (rs : List (RationalLinearFeasibility.Row n)) (S : State n) (t : ℕ) :
    iterate D rs S (t+1) = iterate D rs (advance D rs S) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (advance D rs) ih

theorem loop_eq (D : ℕ) (rs : List (RationalLinearFeasibility.Row n)) (t : ℕ) (S : State n) :
    loop D rs t S = iterate D rs S t := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    rw [loop,iterate_step,← cycleStep_eq]
    cases h : cycleStep D rs S with
    | some U => exact ih U
    | none =>
      change S = iterate D rs S t
      have fix : advance D rs S = S := by rw [← cycleStep_eq,h]; rfl
      clear ih
      induction t with
      | zero => rfl
      | succ t ih => rw [iterate,← ih,fix]

def test (rs : List (RationalLinearFeasibility.Row n)) (R : ℚ) (p s : ℕ) : Bool :=
  let T := iterationBudget n p s
  let c := (loop (gridDenominator n T) rs T (initialState n R)).center
  (badRow rs c).isNone

theorem test_eq (rs : List (RationalLinearFeasibility.Row n)) (R : ℚ) (p s : ℕ) :
    test rs R p s = (weakSolve rs R p s).isSome := by
  simp only [test,weakSolve,loop_eq]
  split
  · next h => rw [h]; rfl
  · next h => exact Option.isNone_eq_false_iff.mpr (Option.isSome_iff_ne_none.mpr h)

def checkBox (q : UnitBox.Question) : Bool :=
  let n := q.cols+2
  let A := padMatrix q.coeff
  let H := dataHeight A q.rhs 1
  test (relaxedRows (gapEpsilon q.rows n H) (boundedRows A q.rhs 1))
    ((n:ℚ)*((1:ℕ)+1:ℚ)) (precisionLog q.rows n H) (radiusLog n 1)

theorem checkBox_eq (q : UnitBox.Question) :
    checkBox q = boundedIntegerDecide q.coeff q.rhs 1 := by
  simp only [checkBox,test_eq,boundedIntegerDecide,integerDecide]

end Polylog.Exact.Ellipsoid
