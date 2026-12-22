import Polylog.Period

/-! A single integer lower bound for all epoch allowances supplies
both a grid resolution and an absolute bound on the stamps. -/
namespace Polylog.Motion
open Grid
def units (L Z : ℕ) := 10^5*L*Z
def resolution (L Z D : ℕ) := 2*units L Z * (2^L * (D+1))
def ceiling (L Z D n : ℕ) := 2*D*(units L Z)^2 + 100*n + 1

variable {L Z D d b n k : ℕ} {z : ℚ}

theorem precision_floor (hl : 0 < L) (hu : 0 < Z) (hb : 0 < b)
    (hz : 1 ≤ z*Z) : 1/(units L Z:ℚ)^2 ≤ allowance b z L := by
  have one : (1:ℚ) ≤ b := by exact_mod_cast hb
  have prod : 1 ≤ ((b:ℚ)*(z*Z))^2 := by
    have := one_le_mul_of_one_le_of_one_le one hz
    exact one_le_pow₀ this
  unfold units allowance
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ ((b:ℚ)*(z*Z))^2*(10^10*(L:ℚ)^2) :=
      mul_le_mul_of_nonneg_right prod (by positivity)
    _ = _ := by ring

theorem resolution_pos (hl : 0 < L) (hu : 0 < Z) (D : ℕ) :
    0 < resolution L Z D := by unfold resolution units; positivity

theorem grid_small (hl : 0 < L) (hu : 0 < Z) (hb : 0 < b)
    (hz : 1 ≤ z*Z) (cap : d ≤ D) :
    2^L * (4*((d:ℚ)*mesh (resolution L Z D))) ≤ allowance b z L := by
  apply le_trans _ (precision_floor hl hu hb hz)
  let a := (2:ℚ)^L*((D:ℚ)+1)
  have a1 : 1 ≤ a := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by simp)
  have up : (2:ℚ)^L * d ≤ a := by
    unfold a
    exact mul_le_mul_of_nonneg_left ((show (d:ℚ) ≤ D by exact_mod_cast cap).trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity)
  have hi := up.trans (show a ≤ a^2 by nlinarith)
  have pos : 0 < (units L Z:ℚ) := by unfold units; positivity
  have ap : 0 < a := by linarith
  have eq : (resolution L Z D:ℚ) = 2*units L Z*a := by
    unfold resolution a
    push_cast; rfl
  unfold mesh
  rw [eq]
  calc
    _ = ((2:ℚ)^L*d/a^2)*(1/(units L Z:ℚ)^2) := by field_simp; ring
    _ ≤ 1/(units L Z:ℚ)^2 :=
      mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hi)

theorem stamp_lt (hl : 0 < L) (hu : 0 < Z) (hb : 0 < b)
    (hz : 1 ≤ z*Z) {c : ℚ} (nn : 0 ≤ c) (up : c ≤ 2*D) (size : k ≤ n) :
    stamp (allowance b z L) b c k < ceiling L Z D n := by
  have pb : (1:ℚ) ≤ b := by exact_mod_cast hb
  have pos : 0 < (units L Z:ℚ) := by unfold units; positivity
  have a := precision_floor hl hu hb hz
  have pd : 0 < allowance b z L := lt_of_lt_of_le (by positivity) a
  have r : c / allowance b z L ≤ 2*D*(units L Z:ℚ)^2 := by
    apply (div_le_div_of_nonneg_right up pd.le).trans
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) a).trans_eq
    field_simp
  have s : 100*(k:ℚ)/b ≤ 100*n := by
    apply (div_le_self (by positivity) pb).trans
    gcongr
  unfold ceiling stamp
  apply Nat.lt_succ_of_le
  have low : (⌊gauge (allowance b z L) b c k⌋₊:ℚ) ≤
      gauge (allowance b z L) b c k := Nat.floor_le (by unfold gauge; positivity)
  exact_mod_cast low.trans (add_le_add r s)

end Polylog.Motion
