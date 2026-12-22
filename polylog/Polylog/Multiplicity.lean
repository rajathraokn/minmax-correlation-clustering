import Polylog.Precision

/-! The two epoch bounds use the same majorant. In the intended
application X = Q^(ν+150), independent of the depth of the record. -/
namespace Polylog.Work
open Motion Finset
variable {L Z k M b X N : ℕ} {z : ℚ}

theorem epoch_ratio (hl : 0 < L) (hu : 0 < Z) (hb : 0 < b) (hz : 1 ≤ z*Z)
    (enc : units L Z ≤ X) (pop : M ≤ b*X) (pair : N ≤ X) :
    2*(N:ℚ)^2*M^2 / allowance b z L ≤ 2*(X:ℚ)^6 := by
  have B : (0:ℚ) < b := by exact_mod_cast hb
  have U : (0:ℚ) < units L Z := by unfold units; positivity
  have zpos : 0 < z := by
    by_contra! h
    linarith only [hz,mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg Z)]
  have pd : 0 < allowance b z L := by unfold allowance; positivity
  have low : (b:ℚ)^2 ≤ (units L Z:ℚ)^2 * allowance b z L := by
    have e : 1 ≤ (z*Z)^2 := one_le_pow₀ hz
    calc
      _ ≤ (b:ℚ)^2*(z*Z)^2 := le_mul_of_one_le_right (sq_nonneg _) e
      _ = _ := by unfold units allowance; push_cast; field_simp; ring
  apply (div_le_iff₀ pd).mpr
  calc
    _ ≤ 2*(X:ℚ)^2 * ((b:ℚ)*X)^2 := by
      have n : (N:ℚ) ≤ X := by exact_mod_cast pair
      have m : (M:ℚ) ≤ (b:ℚ)*X := by exact_mod_cast pop
      gcongr
    _ = 2*(X:ℚ)^4 * b^2 := by ring
    _ ≤ 2*(X:ℚ)^4 * (X^2 * allowance b z L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply low.trans
      gcongr
    _ = _ := by ring

theorem epoch_budget (big : 100 ≤ X) :
    2 + 2*(X:ℚ)^6 + 100*X ≤ (X:ℚ)^8 := by
  have one : (1:ℚ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have a : (100:ℚ) ≤ X := by exact_mod_cast big
  have cap : 100*(X:ℚ) ≤ (X:ℚ)^6 := by
    apply (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg X)).trans
    rw [← sq]
    exact pow_le_pow_right₀ one (by decide)
  have two : (2:ℚ) ≤ (X:ℚ)^6 := by
    have : (X:ℚ)^1 ≤ (X:ℚ)^6 := pow_le_pow_right₀ one (by decide)
    rw [pow_one] at this
    linarith
  have up : (4:ℚ)*(X:ℚ)^6 ≤ (X:ℚ)^8 := by
    rw [show (X:ℚ)^8 = (X:ℚ)^2*X^6 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [cap,two,up]

theorem epoch_bound (hl : 0 < L) (hu : 0 < Z) (hb : 0 < b) (hz : 1 ≤ z*Z)
    (enc : units L Z ≤ X) (pop : M ≤ b*X) (pair : N ≤ X) (big : 100 ≤ X)
    {x y : ℚ} (xy : x ≤ y) (ny : 0 ≤ y) (span : y-x ≤ 2*(N:ℚ)^2*M^2)
    (cap : k ≤ M) (T : Finset ℕ) (u : ℕ → ℚ) (v : ℕ → ℕ)
    (bounds : ∀ i ∈ T, x ≤ u i ∧ u i ≤ y ∧ v i ≤ k) :
    (T.image fun i => stamp (allowance b z L) b (u i) (v i)).card ≤ X^8 := by
  have pb : (0:ℚ) < b := by exact_mod_cast hb
  have pd : 0 < allowance b z L := lt_of_lt_of_le (by unfold units; positivity) (precision_floor hl hu hb hz)
  have h := stamp_count pd pb ny xy (Nat.zero_le k) T u v (by
    intro i hi
    obtain ⟨l,r,s⟩ := bounds i hi
    exact ⟨l,r,Nat.zero_le _,s⟩)
  have d := (div_le_div_of_nonneg_right span pd.le).trans (epoch_ratio hl hu hb hz enc pop pair)
  have w : 100*((k:ℚ)-(↑(0:ℕ):ℚ))/b ≤ 100*X := by
    apply (div_le_iff₀ pb).mpr
    have s : (k:ℚ) ≤ (b:ℚ)*X := by exact_mod_cast cap.trans pop
    push_cast
    linarith
  exact_mod_cast h.le.trans ((add_le_add (add_le_add_right d 2) w).trans (epoch_budget big))

theorem level_count {Q ν old joint P : ℕ} (size : X = Q^(ν+150)) (big : 100 ≤ X)
    (oldCap : old ≤ X^8) (jointCap : joint ≤ X^8) (pair : N ≤ X) (slots : P ≤ X) :
    old*joint*(1+P*N^2) ≤ Q^(20*(ν+150)) := by
  have c : 1+P*N^2 ≤ X^4 := by
    have u : P*N^2 ≤ X^3 := by
      rw [show X^3 = X*X^2 by ring]
      gcongr
    have a : 1 ≤ X^3 := Nat.pow_pos (show 0 < X by omega)
    have b : 2*X^3 ≤ X^4 := by
      rw [show X^4 = X*X^3 by ring]
      exact Nat.mul_le_mul_right _ (show 2 ≤ X by omega)
    omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul oldCap jointCap) c).trans_eq
  rw [← pow_add,← pow_add,size,← pow_mul,Nat.mul_comm 20]


end Polylog.Work
