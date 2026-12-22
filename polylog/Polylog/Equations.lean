import Polylog.CostSearch
import Polylog.Gram

namespace Polylog.Exact.Faces
open Matrix Finset
variable {I K : Type} [Fintype K]

structure Program (I K : Type) where
  A : Matrix I K ℤ
  rhs : I → ℤ
  price : K → ℤ

theorem cost_straight (w : K → ℤ) : Straight (Gram.cost w) := by
  intro x y z t
  simp only [Gram.cost,shift,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

namespace Program
variable (P : Program I K)

def row (i : I) (x : Point K) := Gram.cost (P.A i) x - P.rhs i
def cost := Gram.cost P.price

theorem valid (nn : ∀ x, (∀ i, P.row i x ≤ 0) → 0 ≤ P.cost x) :
    Valid P.row P.cost := by
  refine ⟨?_,cost_straight _,nn⟩
  intro i x y z t
  simp only [row,cost_straight (P.A i) x y z t]
  ring

variable [DecidableEq I] [DecidableEq K]

def left : I ⊕ K → K → ℤ
  | .inl i => P.A i
  | .inr j => fun k => if k = j then 1 else 0

def right : I ⊕ K → ℤ
  | .inl i => P.rhs i
  | .inr _ => 0

omit [DecidableEq I] in
theorem affine (i : I ⊕ K) (x : Point K) :
    Gram.cost (P.left i) x = flag P.row i x + P.right i := by
  cases i with
  | inl i => simp [flag,row,left,right]
  | inr j => simp [flag,left,right,Gram.cost]

variable (s : Finset (I ⊕ K))

def matrix : Matrix (I ⊕ K) K ℤ :=
  Matrix.of fun i j => if i ∈ s then P.left i j else 0
def target (i) := if i ∈ s then P.right i else 0

theorem eval (x : Point K) (i : I ⊕ K) :
    (Gram.cast (P.matrix s) *ᵥ x) i =
      if i ∈ s then flag P.row i x + P.right i else 0 := by
  rw [← P.affine]
  by_cases e : i ∈ s <;>
    simp [Gram.cast,matrix,Matrix.mulVec,dotProduct,e,Gram.cost]

theorem solution {x : Point K} (ok : Meets P.row s x) :
    Gram.Solution (P.matrix s) (P.target s) x := by
  unfold Gram.Solution
  funext i
  rw [P.eval]
  by_cases e : i ∈ s
  · simp [target,e,ok.2 i e]
  · simp [target,e]

theorem unique (rig : Rigid P.row s) : Gram.Unique (P.matrix s) := by
  intro v hv
  change v = blank
  apply rig v
  intro i hi
  have eq := congrFun hv i
  rw [P.eval,ite_eq_left hi] at eq
  have zero := P.affine i blank
  have e : Gram.cost (P.left i) blank = 0 := by simp [Gram.cost,blank]
  rw [e] at zero
  exact add_right_cancel (eq.trans zero)

variable {P} {M : ℕ}

structure Small (P : Program I K) (M : ℕ) : Prop where
  one : 1 ≤ M
  entries : ∀ i j, |P.A i j| ≤ M
  rhs : ∀ i, |P.rhs i| ≤ M
  price : ∀ j, |P.price j| ≤ M

omit [Fintype K] in
theorem Small.matrix (h : P.Small M) : ∀ i j, |P.matrix s i j| ≤ M := by
  intro i j
  have one : (1:ℤ) ≤ M := by exact_mod_cast h.one
  by_cases e : i ∈ s
  · rw [Program.matrix,of_apply,ite_eq_left e]
    cases i with
    | inl i => exact h.entries i j
    | inr k => by_cases q : j = k <;> simp [left,q,one]
  · simp [Program.matrix,e]

omit [Fintype K] in
theorem Small.target (h : P.Small M) : ∀ i, |P.target s i| ≤ M := by
  intro i
  by_cases e : i ∈ s
  · rw [Program.target,ite_eq_left e]
    cases i with
    | inl i => exact h.rhs i
    | inr k => simp [right]
  · simp [Program.target,e]

end Program
end Polylog.Exact.Faces

namespace Polylog.Exact.Faces.Program
open Finset
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (P : Program I K) {M : ℕ}

def denLimit (I K : Type) [Fintype I] [Fintype K] (M : ℕ) :=
  Gram.limit (Fintype.card (I ⊕ K)) (Fintype.card K) M

def amountLimit (I K : Type) [Fintype I] [Fintype K] (M : ℕ) :=
  Gram.priceLimit (Fintype.card (I ⊕ K)) (Fintype.card K) M

theorem bounds (size : P.Small M) :
    Bounded P.row P.cost (denLimit I K M) (amountLimit I K M) := by
  intro s rig x ok
  exact Gram.cost_bound (P.matrix s) (P.target s) (size.matrix s) (size.target s)
    P.price size.price (P.unique s rig) (P.solution s ok)

noncomputable def recover (s) := Gram.recover (P.matrix s) (P.target s)

/-- One feasibility oracle remains. The determinant expression here
is a specification for the recovery phase. -/
theorem optimize (size : P.Small M)
    (nn : ∀ x, (∀ i, P.row i x ≤ 0) → 0 ≤ P.cost x)
    {order : List (I ⊕ K)} (all : ∀ i, i ∈ order) {ask : Queries I K}
    (exactTest : Tests P.row P.cost (denLimit I K M) ask) :
    Correct P.row P.cost
      (viaTests order ask (amountLimit I K M * denLimit I K M ^ 2) P.recover) :=
  viaTests_spec (P.valid nn) (P.bounds size) all exactTest P.recover
    (fun s rig _ ok => Gram.recovery _ _ (P.unique s rig) (P.solution s ok))

end Polylog.Exact.Faces.Program
