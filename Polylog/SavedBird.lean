import Polylog.BoxIndex
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

/-! Bird determinant with one materialized array per iteration.
Use Mathlib's stepEntry directly and compare to the public theorem
det_eq_birdDet. Iterating a function of two indices without tabulation
can recompute earlier layers. -/
namespace Polylog.Exact.SavedBird
open BirdDet

def step (n : ℕ) (A X : Array ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => stepEntry n A (BirdDet.get n X) i.val j.val

def stage (n : ℕ) (A : Array ℤ) : ℕ → Array ℤ
  | 0 => A
  | k+1 => (step n A (stage n A k)).toArray

def det : ℕ → Array ℤ → ℤ
  | 0, _ => 1
  | n+1, A => (-1:ℤ)^n * BirdDet.get (n+1) (stage (n+1) A n) 0 0

theorem read_back {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    BirdDet.get n M.toArray i.val j.val = M i j := by
  have eq := Matrix.ofArray_toArray M
  rw [Matrix.ofArray_eq_of_getD] at eq
  exact congrArg (fun B : Matrix (Fin n) (Fin n) ℤ => B i j) eq

theorem sum_same (n : ℕ) {f g : ℕ → ℤ} (eq : ∀ i, i < n → f i = g i) (lo : ℕ) :
    BirdDet.sumFrom n lo f = BirdDet.sumFrom n lo g := by
  induction lo using BirdDet.sumFrom_induct n with
  | step lo h ih => rw [sumFrom_step _ _ _ h,sumFrom_step n lo g h,eq lo h,ih]
  | stop lo h => rw [sumFrom_stop _ _ _ h,sumFrom_stop n lo g h]

theorem stage_spec (n : ℕ) (A : Array ℤ) (k i j : ℕ) (hi : i < n) (hj : j < n) :
    BirdDet.get n (stage n A k) i j = ((stepEntry n A)^[k] (BirdDet.get n A)) i j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    rw [stage,read_back _ ⟨i,hi⟩ ⟨j,hj⟩,Function.iterate_succ_apply']
    simp only [step,Matrix.of_apply,stepEntry_eq]
    apply congrArg₂ (· + ·)
    · apply congrArg (fun z : ℤ => -z * BirdDet.get n A i j)
      apply sum_same
      exact fun u hu => ih u u hu hu
    · apply sum_same
      exact fun u hu => congrArg (· * BirdDet.get n A u j) (ih i u hi hu)

theorem agrees (n : ℕ) (A : Array ℤ) : det n A = birdDet n A := by
  cases n with
  | zero => rfl
  | succ n => rw [det,birdDet_succ,stage_spec _ _ _ _ _ (Nat.succ_pos _) (Nat.succ_pos _)]

theorem det_correct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : det n M.toArray = M.det := by
  rw [agrees,← BirdDet.det_eq_birdDet M.toArray M.size_toArray,Matrix.ofArray_toArray]

end Polylog.Exact.SavedBird
