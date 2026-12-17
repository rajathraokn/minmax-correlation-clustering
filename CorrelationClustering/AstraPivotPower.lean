import CorrelationClustering.AstraPivotLoop
import CorrelationClustering.AstraPivotCount

namespace CorrelationClustering.Astra.Exec
open LP Face Cut Rate

/-- Scalar width parameters used in the solver. m is the original
row count. The weak call uses a doubled system. -/
def solverBits (m p M i : ℕ) :=
  centerBits p M i + inputBits p M i + dirBits p M i + (dotBits p M i + 1)
    + Elim.detBits p (m*M^2)

theorem solverBits_le {m p M i H : ℕ} (big : 128 ≤ H) (hm : m ≤ H) (hp : p ≤ H)
    (hc : M ≤ H) (hi : i ≤ H) : solverBits m p M i ≤ H^30 := by
  have two : 2 ≤ H := by omega
  have one : 1 ≤ H^0 := by simp
  have few (x : ℕ) (h : x ≤ 128) : x ≤ H^1 := small (h.trans big)
  have succ := plus two (small hp) one
  have lim := times (few 4 (by decide)) succ
  have scale := plus two (plus two (plus two (plus two (few 4 (by decide)) (small hp))
    (small hc)) lim) (small hi)
  have stepDen := times (small big) succ
  have grid := plus two lim (times (small hi)
    (plus two (times scale (small two)) (times stepDen (few 3 (by decide)))))
  have input := plus two (plus two (small hi) (small hc)) grid
  have square := times (small hp) (small hp)
  have dir := plus two square (times input (small hp))
  have dot := times (small hp) (plus two (plus two (small hc) dir) one)
  have inc := plus two (plus two stepDen (plus two (plus two dot one) dir)) one
  have ctr := times (small hi) inc
  have norm := plus two square (times (times (small hm) (raise (small hc) 2)) (small hp))
  have total := plus two (plus two (plus two (plus two ctr input) dir) (plus two dot one)) norm
  exact total.trans (Nat.pow_le_pow_right (by omega) (by decide))

variable {V : Type*} [DecidableEq V]

/-- At every cut number through exhaustion, even on rejected budgets. -/
theorem solverBits_power (xs : List V) (pos neg : V → Finset V) (r B i : ℕ) :
    let n := xs.length
    let m := Fintype.card (Ids (rows xs pos neg B r))
    let p := Fintype.card (Vars xs r)
    let M := height n
    i ≤ fuel p (radiusDen (2*m) p M) →
      solverBits m p M i ≤ (n+524288)^(720*r+3600) := by
  intro n m p M hi
  let N := n+524288
  let k := 4*r+17
  let H := N^(6*k+18)
  have big : 4096 ≤ N := by unfold N; omega
  have two : 2 ≤ N := by omega
  have base : n ≤ N^1 := small (by unfold N; omega)
  have one : 1 ≤ N^0 := by simp
  have rowsLe : m ≤ rowCap n r := by
    simpa only [m,Ids,Fintype.card_coe] using
      (List.toFinset_card_le _).trans (rows_bound xs pos neg B r)
  have hrow : 2*m ≤ N^k := by
    have le : m ≤ N^(4*r+16) := rowsLe.trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (questions_power n r))
    exact (times (small two) le).trans (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have hcol : p ≤ N^k := by
    have cols : p ≤ (n^2+1)^r * n^4 := by
      simpa only [p,Vars,Fintype.card_coe] using
        (List.toFinset_card_le (columns xs r)).trans (columns_bound xs r)
    have h := times (raise (plus two (raise base 2) one) r) (raise base 4)
    exact cols.trans (h.trans (Nat.pow_le_pow_right (by omega)
      (by unfold k; rw [show max (1*2 : ℕ) 0 + 1 = 3 by decide]; omega)))
  have coef : M ≤ N^k :=
    (times (small (show n+3 ≤ N by unfold N; omega))
      (small (show n+1 ≤ N by unfold N; omega))).trans
        (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have pos : 1 ≤ M := by unfold M height; exact Nat.mul_pos (by omega) (by omega)
  have cuts : i ≤ H := hi.trans ((fuel_bound _ _ _ pos).trans (fuel_power big hrow hcol coef))
  have grow : N^k ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  have high : 128 ≤ H := (small (show 128 ≤ N by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have out := solverBits_le high ((show m ≤ 2*m by omega).trans (hrow.trans grow))
    (hcol.trans grow) (coef.trans grow) cuts
  unfold H at out
  rw [← pow_mul] at out
  exact out.trans (Nat.pow_le_pow_right (by omega) (by unfold k; omega))

#print axioms solverBits_power
end CorrelationClustering.Astra.Exec
