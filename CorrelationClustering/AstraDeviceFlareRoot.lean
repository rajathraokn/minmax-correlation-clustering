import CorrelationClustering.AstraDeviceFacetRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History UnitBox

theorem flare_cut (k m w : ℕ) (h : k ≤ m) :
    ((List.range m).flatMap fun i =>
      if k ≤ i then [] else List.replicate w ([] : Tape)) = List.replicate (k*w) [] := by
  induction m generalizing k with
  | zero => simp [show k = 0 by omega]
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases le : k ≤ m
    · rw [if_pos le,List.append_nil,ih k le]
    · have eq : k = m+1 := by omega
      subst k
      rw [if_neg le,Nat.succ_mul,List.replicate_add]
      have e : ((List.range m).flatMap fun i =>
          if m+1 ≤ i then [] else List.replicate w ([] : Tape)) =
          ((List.range m).flatMap fun i =>
          if m ≤ i then [] else List.replicate w ([] : Tape)) := by
        simp only [List.flatMap_def]
        apply congrArg List.flatten
        apply List.map_congr_left
        intro i hi
        have lt := List.mem_range.mp hi
        rw [if_neg (by omega),if_neg (by omega)]
      rw [e,ih m le_rfl]

theorem flare_square (n : ℕ) : vineSize n ≤ n*n := by
  unfold vineSize
  nlinarith [Nat.div_mul_le_self (n*(n+1)) 2,Nat.le_mul_self n]

theorem flare_step (n i : ℕ) :
    ([] : Tape) :: ((List.range (n*n)).flatMap fun k =>
      if vineSize n ≤ k then [] else List.replicate (fernWidth n i) ([] : Tape)) =
      List.replicate (fernWidth n (i+1)) [] := by
  rw [flare_cut _ _ _ (flare_square n),fernWidth,vine_pairs,vine_length,Nat.add_comm 1,
    List.replicate_succ]

theorem flare_width (n i : ℕ) : fernWidth n i ≤ (n+524288)^(2*i) := by
  induction i with
  | zero => simp [fernWidth]
  | succ i ih =>
    rw [fernWidth,vine_pairs,vine_length,Nat.mul_succ,pow_add]
    have t : 1 ≤ (n+524288)^(2*i) := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ (n+524288)^(2*i) + n*n*(n+524288)^(2*i) :=
        Nat.add_le_add t (Nat.mul_le_mul (flare_square n) ih)
      _ = (n+524288)^(2*i) * (1+n*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem flare_cap (n r i : ℕ) (hi : i ≤ r) :
    4*n + 4*fernWidth n i + 4*fernWidth n (i-1) + 3 ≤ clockCap n r ∧
    r+1 ≤ clockCap n r := by
  let z := ((n+524288)^clockStages r)^14
  have cmp (k : ℕ) (hk : k ≤ r) : fernWidth n k ≤ z := by
    refine (flare_width n k).trans ?_
    unfold z
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by unfold clockStages; omega)
  have hn : n + 524288 ≤ z := by
    unfold z
    rw [← pow_mul]
    exact Nat.le_self_pow (by unfold clockStages; omega) _
  have hr : r < z := by
    unfold z
    rw [← pow_mul]
    exact (Nat.lt_two_pow_self : r < 2^r).trans_le ((Nat.pow_le_pow_left (by omega : 2 ≤ n+524288) r).trans
      (Nat.pow_le_pow_right (by omega) (by unfold clockStages; omega)))
  have a := cmp i hi
  have b := cmp (i-1) (by omega)
  change _ ≤ 678*z ∧ r+1 ≤ 678*z
  omega

noncomputable def flarePrice (p : Polynomial ℕ) := Polynomial.X * p.comp (2 * Polynomial.X)

theorem flare_charge (p : Polynomial ℕ) (n r : ℕ) :
    (r+1) * p.eval (2 * clockCap n r) ≤ (flarePrice p).eval (clockCap n r) := by
  rw [flarePrice,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_comp,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  exact Nat.mul_le_mul_right _ (flare_cap n r r le_rfl).2

end CorrelationClustering.Astra.Exec.Bits.Radial.Device
