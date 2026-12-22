import Polylog.Equations

/-! Send a single integer feasibility problem per decision. Keep all
original rows, duplicate each selected equation with both signs and
append the objective upper bound. Dimensions do not depend on the
accepted subset. -/
namespace Polylog.Exact.Faces
open Matrix Finset

abbrev Index (I K : Type) := I ⊕ (Bool × (I ⊕ K)) ⊕ Unit

structure Question (I K : Type) where
  A : Matrix I K ℤ
  rhs : I → ℤ

variable {I K : Type} [Fintype K]

def Question.Feasible (Q : Question I K) :=
  ∃ x, ∀ i, Gram.cost (Q.A i) x ≤ Q.rhs i

def Question.Height (Q : Question I K) (N : ℕ) :=
  (∀ i j, |Q.A i j| ≤ N) ∧ (∀ i, |Q.rhs i| ≤ N)

namespace Program
variable [DecidableEq I] [DecidableEq K] (P : Program I K)

def weights (s : Finset (I ⊕ K)) (D : ℕ) : Index I K → K → ℤ
  | .inl i => P.A i
  | .inr (.inl (false,i)) => (P.matrix s) i
  | .inr (.inl (true,i)) => fun j => -(P.matrix s i j)
  | .inr (.inr _) => fun j => (D:ℤ)^2 * P.price j

def bias (s : Finset (I ⊕ K)) (j : ℕ) : Index I K → ℤ
  | .inl i => P.rhs i
  | .inr (.inl (false,i)) => P.target s i
  | .inr (.inl (true,i)) => -(P.target s i)
  | .inr (.inr _) => j

def question (D : ℕ) (s : Finset (I ⊕ K)) (j : ℕ) : Question (Index I K) K :=
  ⟨Matrix.of (P.weights s D),P.bias s j⟩

theorem encoded (D : ℕ) (s : Finset (I ⊕ K)) (j : ℕ) (x : Point K) :
    (∀ i, Gram.cost (P.weights s D i) x ≤ P.bias s j i) ↔
      (∀ i, P.row i x ≤ 0) ∧ (∀ i, Gram.cost (P.matrix s i) x = P.target s i) ∧
        P.cost x * (D:ℚ)^2 ≤ j := by
  have neg (w : K → ℤ) : Gram.cost (fun i => -w i) x = -Gram.cost w x := by
    simp [Gram.cost]
  have scale : Gram.cost (fun i => (D:ℤ)^2 * P.price i) x = P.cost x * (D:ℚ)^2 := by
    rw [mul_comm]
    simp only [cost,Gram.cost,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_sum,mul_assoc]
  constructor
  · intro h
    refine ⟨fun i => sub_nonpos.mpr (h (.inl i)),fun i => le_antisymm
      (h (.inr (.inl (false,i)))) ?_,?_⟩
    · simpa only [weights,bias,neg,Int.cast_neg,neg_le_neg_iff] using h (.inr (.inl (true,i)))
    · simpa only [weights,bias,scale,Int.cast_natCast] using h (.inr (.inr ()))
  · rintro ⟨le,eq,hi⟩ (i|⟨b,i⟩|u)
    · exact sub_nonpos.mp (le i)
    · cases b
      · exact (eq i).le
      · simp only [weights,bias,neg,Int.cast_neg,eq,le_refl]
    · simpa only [weights,bias,scale,Int.cast_natCast] using hi

theorem question_iff (D : ℕ) (s : Finset (I ⊕ K)) (j : ℕ) :
    (P.question D s j).Feasible ↔ ∃ x, Meets P.row s x ∧ P.cost x*(D:ℚ)^2 ≤ j := by
  apply exists_congr
  intro x
  change (∀ i, Gram.cost (P.weights s D i) x ≤ P.bias s j i) ↔ _
  rw [P.encoded]
  constructor
  · rintro ⟨le,eq,hi⟩
    refine ⟨⟨le,?_⟩,hi⟩
    intro i mem
    have e : (Gram.cast (P.matrix s) *ᵥ x) i = P.target s i := eq i
    rw [P.eval,ite_eq_left mem,target,ite_eq_left mem] at e
    exact add_right_cancel (e.trans (zero_add _).symm)
  · rintro ⟨ok,hi⟩
    exact ⟨ok.1,fun i => congrFun (P.solution s ok) i,hi⟩

omit [Fintype K] in
theorem question_height {M : ℕ} (size : P.Small M) (D : ℕ) (s : Finset (I ⊕ K)) (j : ℕ) :
    (P.question D s j).Height (M+D^2*M+j) := by
  have le : (M:ℤ) ≤ ((M+D^2*M+j:ℕ):ℤ) := by exact_mod_cast (show M ≤ M+D^2*M+j by omega)
  constructor
  · rintro (i|⟨b,i⟩|u) k
    · exact (size.entries i k).trans le
    · cases b
      · exact (size.matrix s i k).trans le
      · change |-(P.matrix s i k)| ≤ _
        rw [abs_neg]
        exact (size.matrix s i k).trans le
    · change |(D:ℤ)^2 * P.price k| ≤ _
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (size.price k) (sq_nonneg _)).trans
        (by exact_mod_cast (show D^2*M ≤ M+D^2*M+j by omega))
  · rintro (i|⟨b,i⟩|u)
    · exact (size.rhs i).trans le
    · cases b
      · exact (size.target s i).trans le
      · change |-(P.target s i)| ≤ _
        rw [abs_neg]
        exact (size.target s i).trans le
    · change |(j:ℤ)| ≤ _
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (show j ≤ M+D^2*M+j by omega)

theorem ask_correct (oracle : Question (Index I K) K → Bool)
    (ok : ∀ q, oracle q = true ↔ q.Feasible) (D : ℕ) :
    Tests P.row P.cost D (fun s j => oracle (P.question D s j)) :=
  fun s j => (ok _).trans (P.question_iff D s j)

end Program
end Polylog.Exact.Faces

/-! Any feasible signed integer system has a solution of controlled
magnitude. Scale the columns once to ask a rational unit-cube question. -/
namespace Polylog.Exact.Faces.Question
open Matrix Finset
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (Q : Question I K)

def zeroCost : Program I K := ⟨Q.A,Q.rhs,fun _ => 0⟩

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem zero_meets (x : Point K) :
    Meets Q.zeroCost.row ∅ x ↔ ∀ i, Gram.cost (Q.A i) x ≤ Q.rhs i := by
  simp [zeroCost,Meets,Program.row]

theorem bounded_witness {M : ℕ} (size : Q.Height M) (one : 1 ≤ M) (hit : Q.Feasible) :
    ∃ x, (∀ i, Gram.cost (Q.A i) x ≤ Q.rhs i) ∧
      ∀ j, |x j| ≤ (Program.denLimit I K M : ℚ) := by
  have sm : Q.zeroCost.Small M :=
    ⟨one,size.1,size.2,by simp [zeroCost]⟩
  have good : Valid Q.zeroCost.row Q.zeroCost.cost :=
    Q.zeroCost.valid (fun x _ => by simp [zeroCost,Program.cost,Gram.cost])
  obtain ⟨w,ok⟩ := hit
  obtain ⟨s,x,_,best,meet,rig⟩ := good.attains_rigid (s := ∅) ⟨w,(Q.zero_meets w).mpr ok⟩
  refine ⟨x,(Q.zero_meets x).mp best.1,?_⟩
  intro j
  let T := Q.zeroCost.matrix s
  let b := Q.zeroCost.target s
  have nz := Gram.regular T (Q.zeroCost.unique s rig)
  have eq := Gram.identity T b (Q.zeroCost.solution s meet) j
  have cap := (Gram.bounds T b (sm.matrix s) (sm.target s)).2 j
  have low : (1:ℚ) ≤ |((Tᵀ*T).det:ℚ)| := by exact_mod_cast Int.one_le_abs nz
  apply (le_mul_of_one_le_left (abs_nonneg (x j)) low).trans
  rw [← abs_mul,← eq]
  exact_mod_cast cap

def Cube (q : Question I K) :=
  ∃ x, (∀ i, Gram.cost (q.A i) x ≤ q.rhs i) ∧ ∀ j, |x j| ≤ 1

def rescale (S : ℕ) : Question I K :=
  ⟨Matrix.of fun i j => (S:ℤ)*Q.A i j,Q.rhs⟩

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem rescale_eval (S : ℕ) (i : I) (y : Point K) :
    Gram.cost ((Q.rescale S).A i) y = Gram.cost (Q.A i) (fun j => (S:ℚ)*y j) := by
  unfold Gram.cost
  refine sum_congr rfl fun j _ => ?_
  simp only [rescale,Matrix.of_apply,Int.cast_mul,Int.cast_natCast]
  ring

theorem cube_iff {M : ℕ} (size : Q.Height M) (one : 1 ≤ M) :
    (Q.rescale (Program.denLimit I K M+1)).Cube ↔ Q.Feasible := by
  let S := Program.denLimit I K M+1
  have pos : 0 < (S:ℚ) := by unfold S; positivity
  constructor
  · rintro ⟨y,le,_⟩
    exact ⟨fun j => S*y j,fun i => (Q.rescale_eval S i y).symm.trans_le (le i)⟩
  · intro hit
    obtain ⟨x,ok,bound⟩ := Q.bounded_witness size one hit
    refine ⟨fun j => x j / S,?_,?_⟩
    · intro i
      rw [Q.rescale_eval]
      have eq : (fun j => (S:ℚ)*(x j / S)) = x :=
        funext fun j => mul_div_cancel₀ _ pos.ne'
      rw [eq]
      exact ok i
    · intro j
      rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul]
      exact (bound j).trans (Nat.cast_le.mpr (Nat.le_succ _))

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem rescale_height {M S : ℕ} (size : Q.Height M) (one : 1 ≤ S) :
    (Q.rescale S).Height (S*M) := by
  refine ⟨?_,fun i => (size.2 i).trans (by exact_mod_cast Nat.le_mul_of_pos_left M one)⟩
  intro i j
  change |(S:ℤ)*Q.A i j| ≤ _
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg S),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (size.1 _ _) (Int.natCast_nonneg _)

end Polylog.Exact.Faces.Question
