import CorrelationClustering.AstraWordCuts

namespace CorrelationClustering.Astra.Exec
open LP Rate

theorem scale_fee (b : ℕ) : Bits.scaleFee b ≤ Bits.scalarFee b := by
  unfold Bits.scaleFee Bits.scalarFee Bits.reduceFee Bits.passFee
  nlinarith [Nat.zero_le (b^3)]

theorem round_power {l t m p M i H : ℕ} (big : 512 ≤ H) (hl : l ≤ H) (ht : t ≤ H)
    (hm : m ≤ H) (hp : p ≤ H) (hc : M ≤ H) (hi : i ≤ H) :
    Bits.roundFee l t m p M i ≤ H^140 := by
  have two : 2 ≤ H := by omega
  have one : 1 ≤ H^0 := by simp
  have few (x : ℕ) (h : x ≤ 512) : x ≤ H^1 := small (h.trans big)
  have succ := plus two (small hp) one
  have dims := times succ (plus two (small hc) one)
  have core := plus two (times (few 3 (by decide)) (small hp)) (few 5 (by decide))
  have rad := times dims (plus two (times core (plus two (small hm) (small two))) one)
  have width := solverBits_le (by omega : 128 ≤ H) hm hp hc hi
  unfold solverBits at width
  have center : Cut.centerBits p M i ≤ H^30 := by omega
  have input : Cut.inputBits p M i ≤ H^30 := by omega
  have dir : Cut.dirBits p M i ≤ H^30 := by omega
  have dot : Cut.dotBits p M i ≤ H^30 := by omega
  have row : Bits.rowBits m p M i ≤ H^40 :=
    (plus two (plus two (plus two
      (times (small hp) (plus two (plus two (small hc) center) one)) (small hc)) one) rad).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have move : Bits.moveBits p M i ≤ H^40 := by
    have low := plus two (plus two (small two) (small hc)) (times (few 128 (by decide)) succ)
    have out := plus two (plus two (plus two (plus two low input) center) dir) (plus two dot one)
    exact out.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have scalar {x k : ℕ} (hx : x ≤ H^k) : Bits.scalarFee x ≤ H^(1+(max k 0+1)*3) :=
    times (small big) (raise (plus two hx one) 3)
  have rows := times (small ht) (times succ (plus two (scalar row) (scalar row)))
  have d := scalar dot
  have sc := (scale_fee _).trans d
  have charge := times (few 19 (by decide)) (scalar
    (times (few 19 (by decide)) (plus two move one)))
  have cells := times (plus two (raise (small hl) 2) (small hl)) charge
  have out := plus two rows (plus two (plus two (times (small hp) (plus two d d)) sc) cells)
  exact out.trans (Nat.pow_le_pow_right (by omega) (by decide))

def roundCap (n r : ℕ) := (n+524288)^(3360*r+16800)

variable {V : Type*} [DecidableEq V]
open Face

theorem budget_round (xs : List V) (pos neg : V → Finset V) (r B i : ℕ) :
    let rs := rows xs pos neg B r
    let m := Fintype.card (Bool × Ids rs)
    let p := Fintype.card (Vars xs r)
    let M := height xs.length
    i ≤ Cut.fuel p (Cut.radiusDen m p M) →
      Bits.roundFee (keys xs r).length ([false,true].product (indices rs)).length m p M i ≤
        roundCap xs.length r := by
  intro rs m p M hi
  let n := xs.length
  let N := n+524288
  let k := 4*r+17
  let H := N^(6*k+18)
  have big : 4096 ≤ N := by unfold N; omega
  have two : 2 ≤ N := by omega
  have one : 1 ≤ N^0 := by simp
  have base : n ≤ N^1 := small (by unfold N; omega)
  have rowsLe : rs.length ≤ N^(4*r+16) :=
    (rows_bound xs pos neg B r).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (questions_power n r))
  have twice : 2*rs.length ≤ N^k :=
    (times (small two) rowsLe).trans (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have count : m ≤ N^k := by
    simp only [m,Fintype.card_prod,Fintype.card_bool,Ids,Fintype.card_coe]
    exact (Nat.mul_le_mul_left 2 (List.toFinset_card_le rs)).trans twice
  have len : (columns xs r).length ≤ N^k := by
    have lim := times (raise (plus two (raise base 2) one) r) (raise base 4)
    exact (columns_bound xs r).trans (lim.trans (Nat.pow_le_pow_right (by omega)
      (by unfold k; rw [show max (1*2 : ℕ) 0 + 1 = 3 by decide]; omega)))
  have col : p ≤ N^k := by
    simpa only [p,Vars,Fintype.card_coe] using (List.toFinset_card_le (columns xs r)).trans len
  have coeff : M ≤ N^k :=
    (times (small (show n+3 ≤ N by unfold N; omega)) (small (show n+1 ≤ N by unfold N; omega))).trans
      (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
  have posM : 1 ≤ M := by unfold M height; exact Nat.mul_pos (by omega) (by omega)
  have lim : i ≤ H := hi.trans ((Cut.fuel_bound _ _ _ posM).trans (Cut.fuel_power big count col coeff))
  have grow : N^k ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  have high : 512 ≤ H := (small (show 512 ≤ N by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have size : ([false,true].product (indices rs)).length = 2*rs.length := by
    exact (List.length_product [false,true] (indices rs)).trans
      (congrArg (2*·) (indices_size rs))
  simp only [keys,List.length_map,List.length_attach,size]
  have out := round_power high (len.trans grow) (twice.trans grow) (count.trans grow)
    (col.trans grow) (coeff.trans grow) lim
  unfold H at out
  rw [← pow_mul] at out
  rw [show (6*k+18)*140 = 3360*r+16800 by unfold k; ring] at out
  exact out

#print axioms budget_round
end CorrelationClustering.Astra.Exec
