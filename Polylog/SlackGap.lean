import Polylog.BoxOptimization

/-! Exact feasibility from a rational solution with tiny additive error.
Minimize a single slack using the earlier rational denominator theorem.
No bound on the candidate's coordinates, compactness or conversion
to an extreme point over the reals is needed. -/
namespace Polylog.Exact.Faces.Question
open Finset
variable {I K : Type} [Fintype K] (Q : Question I K)

def relaxed : Program (I ⊕ Unit) (K ⊕ Unit) where
  A := Matrix.of fun i j =>
    match i, j with
    | .inl r, .inl k => Q.A r k
    | .inr _, .inl _ => 0
    | _, .inr _ => -1
  rhs i := Sum.elim Q.rhs (fun _ => 0) i
  price j := Sum.elim (fun _ => 0) (fun _ => 1) j

def slack (z : Point (K ⊕ Unit)) := z (.inr ())

theorem relaxed_price (z) : Q.relaxed.cost z = slack z := by
  simp [relaxed,Program.cost,Gram.cost,Fintype.sum_sum_type,slack]

theorem relaxed_rows (z) :
    (∀ i, Q.relaxed.row i z ≤ 0) ↔
      (∀ i, Gram.cost (Q.A i) (fun j => z (.inl j)) ≤ Q.rhs i + slack z) ∧ 0 ≤ slack z := by
  have a (i) : Q.relaxed.row (.inl i) z =
      Gram.cost (Q.A i) (fun j => z (.inl j)) - slack z - Q.rhs i := by
    simp [relaxed,Program.row,Gram.cost,Fintype.sum_sum_type,slack,sub_eq_add_neg]
  have b : Q.relaxed.row (.inr ()) z = -slack z := by
    simp [relaxed,Program.row,Gram.cost,Fintype.sum_sum_type,slack]
  constructor
  · intro h
    refine ⟨fun i => ?_,?_⟩
    · have l := h (.inl i)
      rw [a,sub_nonpos,sub_le_iff_le_add] at l
      exact l
    · simpa only [b,neg_nonpos] using h (.inr ())
  · rintro ⟨le,nn⟩ (i|u)
    · rw [a,sub_nonpos,sub_le_iff_le_add]
      exact le i
    · cases u
      rw [b,neg_nonpos]
      exact nn

omit [Fintype K] in
theorem relaxed_small {M : ℕ} (size : Q.Height M) (one : 1 ≤ M) :
    Q.relaxed.Small M := by
  have l : (1:ℤ) ≤ M := by exact_mod_cast one
  refine ⟨one,?_,?_,?_⟩
  · rintro (i|i) (j|j)
    · exact size.1 i j
    all_goals simp [relaxed,l]
  · rintro (i|i)
    · exact size.2 i
    · simp [relaxed]
  · rintro (j|j) <;> simp [relaxed,l]

theorem positive_gap {x : ℚ} {D : ℕ} (hx : 0 < x) (le : x.den ≤ D) :
    1 ≤ x*(D:ℚ) := by
  have pos : (0:ℚ) < x.num := by
    rw [← Rat.mul_den_eq_num]
    exact mul_pos hx (by exact_mod_cast x.den_pos)
  have pl : 1 ≤ x.num := by
    have : (0:ℤ) < x.num := by exact_mod_cast pos
    omega
  calc
    (1:ℚ) ≤ x.num := by exact_mod_cast pl
    _ = x*x.den := (Rat.mul_den_eq_num _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast le) hx.le

variable [Fintype I]

def toleranceDen (m n M : ℕ) := Gram.limit (m+2*(n+1)) (n+1) M

theorem relaxed_limit (I K : Type) [Fintype I] [Fintype K] (M : ℕ) :
    Program.denLimit (I ⊕ Unit) (K ⊕ Unit) M ≤ toleranceDen (Fintype.card I) (Fintype.card K) M := by
  simp only [Program.denLimit,toleranceDen,Gram.limit,Fintype.card_sum,Fintype.card_unit]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)

theorem exact_of_approx {M : ℕ} (size : Q.Height M) (one : 1 ≤ M) (x : K → ℚ)
    {δ : ℚ} (nn : 0 ≤ δ) (tiny : δ * (toleranceDen (Fintype.card I) (Fintype.card K) M:ℚ) < 1)
    (test : ∀ i, Gram.cost (Q.A i) x ≤ Q.rhs i + δ) : Q.Feasible := by
  classical
  let p := Q.relaxed
  have low (z) (h : ∀ i, p.row i z ≤ 0) : 0 ≤ p.cost z :=
    (Q.relaxed_price z).symm ▸ ((Q.relaxed_rows z).mp h).2
  let y : Point (K ⊕ Unit) := Sum.elim x (fun _ => δ)
  have ok : Meets p.row ∅ y := ⟨(Q.relaxed_rows _).mpr ⟨test,nn⟩,by simp⟩
  obtain ⟨z,best,den,_⟩ :=
    small_minimum (p.valid low) (p.bounds (Q.relaxed_small size one)) ∅ ⟨y,ok⟩
  have bound : slack z ≤ δ := by
    have h := best.2 y ok
    rw [show p = Q.relaxed by rfl,Q.relaxed_price,Q.relaxed_price] at h
    exact h
  obtain ⟨le,nz⟩ := (Q.relaxed_rows z).mp best.1.1
  have eq : slack z = 0 := by
    by_contra ne
    have d : (slack z).den ≤ toleranceDen (Fintype.card I) (Fintype.card K) M := by
      rw [← Q.relaxed_price]
      exact den.trans (relaxed_limit I K M)
    exact (not_le_of_gt tiny) ((positive_gap (lt_of_le_of_ne nz (Ne.symm ne)) d).trans
      (mul_le_mul_of_nonneg_right bound (by positivity)))
  exact ⟨fun j => z (.inl j),fun i => by simpa only [eq,add_zero] using le i⟩

end Polylog.Exact.Faces.Question
