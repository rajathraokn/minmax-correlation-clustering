import Polylog.Base

/-! Compress an epoch to one witness per marked row. The length of
the original execution is irrelevant. The additive error is paid once
per compressed time step, by adding it to the clock. -/
namespace Polylog.Motion
open Finset
variable {A : Type} (S : Finset A) (f : ℕ → A → ℚ) (c : ℕ → ℚ)

def energy (s : ℕ) (t : A → ℕ) :=
  ∑ a ∈ S, (f (t a) a - f s a)^2

private theorem combine (n : ℚ) (x y z : ℚ) :
    n*(x-z)^2 ≤ (n+1)*(x-y)^2 + n*(n+1)*(y-z)^2 := by
  linarith only [sq_nonneg ((x-y)-n*(y-z))]

/-- Divide the possible observation indices in halves. A witness in
the right half also needs the single jump to the midpoint. -/
theorem maximal (clock : ∀ i j, i ≤ j → energy S f i (fun _ => j) ≤ c j-c i)
    (h s : ℕ) (t : A → ℕ) (bounds : ∀ a, s ≤ t a ∧ t a ≤ s+2^h) :
    energy S f s t ≤ ((h:ℚ)+1)^2 * (c (s+2^h)-c s) := by
  induction h generalizing s t with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_add,one_pow,one_mul] at bounds ⊢
    refine le_trans (sum_le_sum fun a _ => ?_) (clock s (s+1) (by omega))
    have := bounds a
    rcases show t a = s ∨ t a = s+1 by omega with e|e
    · simp [e,sq_nonneg]
    · rw [e]
  | succ h ih =>
    let m := s+2^h
    let n := (h:ℚ)+1
    let u := fun a => if t a ≤ m then t a else s
    let v := fun a => if t a ≤ m then m else t a
    have eq : s+2^(h+1) = m+2^h := by unfold m; ring
    simp only [eq] at bounds ⊢
    have hm : s ≤ m := Nat.le_add_right _ _
    have L := ih s u (fun a => by
      have := bounds a
      change s ≤ u a ∧ u a ≤ m
      unfold u
      split <;> omega)
    have R := ih m v (fun a => by
      have := bounds a
      unfold v
      split <;> omega)
    have jump : energy S f s (fun _ => m) ≤ c (m+2^h)-c s := by
      have z : 0 ≤ energy S f m (fun _ => m+2^h) := sum_nonneg fun _ _ => sq_nonneg _
      linarith [clock s m hm,clock m (m+2^h) (Nat.le_add_right _ _)]
    have pn : 0 < n := by unfold n; positivity
    have aux : n * energy S f s t ≤
        (n+1)*(energy S f s u + energy S f m v) + n*(n+1)*energy S f s (fun _ => m) := by
      simp only [energy,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun a _ => ?_
      dsimp only [u,v]
      split
      · simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
        nlinarith [sq_nonneg (f (t a) a - f s a),mul_nonneg
          (show 0 ≤ n*(n+1) by positivity) (sq_nonneg (f m a-f s a))]
      · simpa using combine n (f (t a) a) (f m a) (f s a)
    have pieces : energy S f s u + energy S f m v ≤ n^2 * (c (m+2^h)-c s) := by
      change energy S f s u ≤ n^2*(c m-c s) at L
      change energy S f m v ≤ n^2*(c (m+2^h)-c m) at R
      linarith
    rw [Nat.cast_succ]
    apply (mul_le_mul_iff_right₀ pn).mp
    refine aux.trans ?_
    change _ ≤ n*((n+1)^2 * _)
    exact (add_le_add (mul_le_mul_of_nonneg_left pieces (by positivity : 0 ≤ n+1))
      (mul_le_mul_of_nonneg_left jump (by positivity : 0 ≤ n*(n+1)))).trans_eq (by ring)

end Polylog.Motion
