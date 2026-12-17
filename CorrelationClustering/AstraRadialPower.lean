import CorrelationClustering.AstraRadialRoom

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Rate
variable {V : Type*} {xs : List V} {r i s Z : ℕ}

theorem room_power (hn : 0 < xs.length) (scale : ScaleAt xs.length r i Z)
    (hi : i ≤ r) (D : ℚ) (hd : D ≤ 1) [DecidableEq V] (w : Col V → ℚ)
    (safe : SafeState xs.length r s w) :
    room xs (distance w) ⌊D / (32 * (1 / (128 * (Z : ℚ))))⌋₊ (rounds xs.length) Z ≤
      (xs.length+524288)^(7*r+19) := by
  let n := xs.length
  let N := n+524288
  have two : 2 ≤ N := by unfold N; omega
  have one : 1 ≤ N^0 := by simp
  have u : 524288 ≤ N := by unfold N; omega
  have a := small (show 16 ≤ N by omega)
  have b := small (show n ≤ N by unfold N; omega)
  have c := small (show n+1 ≤ N by unfold N; omega)
  have z : Z ≤ N^(3*r+4) := (scale_bound hn scale).trans
    ((Rate.times (raise (Rate.times (small u) (raise b 2)) i) (raise (Rate.times (small two) b) 2)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have m := (grid_bound hn scale hi D hd).1.trans
    (Rate.times (Rate.times a (Nat.pow_le_pow_left u r)) (raise b (2*r+2)))
  have k := small ((Nat.add_le_add_right (rounds_le hn) 1).trans
    (show n+1 ≤ N by unfold N; omega))
  have rad := Rate.times (Rate.times (small u) k) (Rate.plus two z one)
  unfold room
  refine max_le (max_le ((Rate.times a c).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    ((Rate.times a (Rate.plus two m one)).trans (Nat.pow_le_pow_right (by omega) (by omega))))
    (max_le (rad.trans (Nat.pow_le_pow_right (by omega) (by omega))) ?_)
  rw [widest_le]
  intro p _
  have x := digits_le (safe.1 ([],p.1,p.2,p.1,p.2) (Nat.zero_le _))
  exact x.trans ((Rate.plus two (tableBits_power n r) one).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

theorem reserve_power {H reads n : ℕ} (size : H ≤ (n+524288)^(7*r+19))
    (le : reads+n*n ≤ perNode n r) : reserve n reads H ≤ thresholdCap n r := by
  have price : perNode n r ≤ (n+524288)^(4*r+20) := by
    refine le_trans ?_ (slots_power n r)
    unfold slotCap
    apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have out := Rate.plus (by omega : 2 ≤ n+524288) (raise size 6)
    (Rate.times (le.trans price) (raise size 4))
  exact out.trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms room_power
#print axioms reserve_power
end CorrelationClustering.Astra.Exec.Bits.Radial
