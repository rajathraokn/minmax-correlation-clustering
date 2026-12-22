import Polylog.BirdSolve

/-! A bound for the signed integers in every array, including the
temporary sums in the two tails defining each Bird entry. -/
namespace Polylog.Exact.SavedBird
open BirdDet

def Bounded (n : ℕ) (X : Array ℤ) (M : ℤ) :=
  ∀ i j, i < n → j < n → |BirdDet.get n X i j| ≤ M

theorem suffix {n : ℕ} {M : ℤ} {f : ℕ → ℤ}
    (pos : 0 ≤ M) (small : ∀ i, i < n → |f i| ≤ M) (lo : ℕ) :
    |BirdDet.sumFrom n lo f| ≤ (↑(n-lo) : ℤ)*M := by
  induction lo using BirdDet.sumFrom_induct n with
  | stop lo h => rw [sumFrom_stop n lo f h,abs_zero]; exact mul_nonneg (by positivity) pos
  | step lo h ih =>
    rw [sumFrom_step n lo f h]
    apply (abs_add_le _ _).trans
    apply (add_le_add (small lo h) ih).trans
    rw [show n-lo = n-(lo+1)+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

theorem total {n : ℕ} {M : ℤ} {f : ℕ → ℤ}
    (pos : 0 ≤ M) (small : ∀ i, i < n → |f i| ≤ M) (lo : ℕ) :
    |BirdDet.sumFrom n lo f| ≤ n*M :=
  (suffix pos small lo).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n lo) pos)

theorem step_bound {n : ℕ} {X A : Array ℤ} {B M : ℤ}
    (bp : 0 ≤ B) (mp : 0 ≤ M) (a : Bounded n A B) (b : Bounded n X M)
    (i j : ℕ) (hi : i < n) (hj : j < n) :
    |stepEntry n A (BirdDet.get n X) i j| ≤ 2*n*B*M := by
  rw [stepEntry_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg]
  have u := total (n := n) (f := fun k => BirdDet.get n X k k) mp (fun k hk => b k k hk hk) (i+1)
  have v := total (n := n) (f := fun k => BirdDet.get n X i k * BirdDet.get n A k j)
    (mul_nonneg mp bp) (fun k hk => by
      rw [abs_mul]
      exact mul_le_mul (b i k hi hk) (a k j hk hj) (abs_nonneg _) mp) (i+1)
  apply (add_le_add (mul_le_mul u (a i j hi hj) (abs_nonneg _) (by positivity)) v).trans
  exact le_of_eq (by ring)

theorem stage_bound {n : ℕ} {A : Array ℤ} {B : ℤ} (pos : 0 ≤ B) (ht : Bounded n A B) (k : ℕ) :
    Bounded n (stage n A k) ((2*n*B)^k*B) := by
  induction k with
  | zero => simpa [stage] using ht
  | succ k ih =>
    intro i j hi hj
    rw [stage,read_back _ ⟨i,hi⟩ ⟨j,hj⟩,pow_succ',mul_assoc]
    exact step_bound pos (by positivity) ht ih i j hi hj

def entries (n e : ℕ) := n*(1+n+e)+e

theorem stage_bits {n e : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (ht : ∀ i j, |T i j| ≤ 2^e) {k : ℕ} (hk : k ≤ n) :
    Bounded n (stage n T.toArray k) (2^entries n e) := by
  have a : Bounded n T.toArray (2^e) := by
    intro i j hi hj
    rw [read_back T ⟨i,hi⟩ ⟨j,hj⟩]
    exact ht _ _
  have f : (2:ℤ)*n*2^e ≤ 2^(1+n+e) := by
    rw [pow_add,pow_add,pow_one]
    have hn : (n:ℤ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by decide)) (by positivity)
  intro i j hi hj
  apply (stage_bound (by positivity) a k i j hi hj).trans
  rw [entries,Nat.mul_comm n,pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) f k).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by decide)) hk)) (by positivity)

end Polylog.Exact.SavedBird
