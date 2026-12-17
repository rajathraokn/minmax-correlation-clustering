import CorrelationClustering.AstraDyadic

namespace CorrelationClustering.Astra.Exec

/-- All scales reachable by following light or heavy recursive calls. -/
inductive ScaleAt (n r : ℕ) : ℕ → ℕ → Prop
  | start : ScaleAt n r 0 ((rootA n r)^2)
  | left {i Z} : ScaleAt n r i Z → ScaleAt n r (i+1) (lightZ (rounds n) Z)
  | right {i Z} : ScaleAt n r i Z → ScaleAt n r (i+1) (heavyZ (rounds n) Z)

theorem rounds_le {n : ℕ} (hn : 0 < n) : rounds n ≤ n := by
  have le : 2^n.log2 ≤ n := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hn.ne'
  exact lt_of_lt_of_le Nat.lt_two_pow_self le

theorem scale_bound {n r i Z : ℕ} (hn : 0 < n) (path : ScaleAt n r i Z) :
    Z ≤ (524288*n^2)^i * (2*n)^2 := by
  have cap := rounds_le hn
  induction path with
  | start =>
    rw [pow_zero,one_mul]
    apply Nat.pow_le_pow_left
    rw [rootA,pow_succ']
    apply Nat.mul_le_mul_left
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _))
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hn.ne'
  | left _ ih =>
    rw [lightZ,pow_succ' (524288*n^2),mul_assoc (524288*n^2)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (cap.trans (by nlinarith))) ih
  | right _ ih =>
    rw [heavyZ,pow_succ' (524288*n^2),mul_assoc (524288*n^2)]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left cap 2).trans
      (Nat.le_mul_of_pos_left _ (by decide))) ih

/-- The outer scan has at most 16·524288^r·n^(2r+2) candidates.
The inner scan uses only 2·rounds n. -/
theorem grid_bound {n r i Z : ℕ} (hn : 0 < n) (path : ScaleAt n r i Z) (depth : i ≤ r)
    (D : ℚ) (hd : D ≤ 1) :
    ⌊D / (32 * (1 / (128 * (Z : ℚ))))⌋₊ ≤ 16 * 524288^r * n^(2*r+2) ∧
    2 * rounds n ≤ 2*n := by
  refine ⟨?_,Nat.mul_le_mul_left _ (rounds_le hn)⟩
  apply Nat.floor_le_of_le
  have eq : D / (32 * (1 / (128 * (Z : ℚ)))) = 4*D*Z := by
    rw [div_eq_mul_inv, mul_inv_rev, one_div, inv_inv]
    ring
  rw [eq]
  have z := (scale_bound hn path).trans (Nat.mul_le_mul_right ((2*n)^2)
    (Nat.pow_le_pow_right (by positivity) depth))
  calc
    _ ≤ 4 * (1 : ℚ) * Z := by gcongr
    _ ≤ 4 * (1 : ℚ) * ↑((524288*n^2)^r * (2*n)^2 : ℕ) := by gcongr
    _ = _ := by push_cast; rw [mul_pow, pow_add, pow_mul]; ring

#print axioms scale_bound
#print axioms grid_bound
end CorrelationClustering.Astra.Exec
