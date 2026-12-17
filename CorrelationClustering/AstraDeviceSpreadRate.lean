import CorrelationClustering.AstraDeviceSpreadBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def spreadCell (c : ℕ) (x : Tape) := if c = 0 then [] else x

theorem spread_rate (n c : ℕ) (x v : Tape) (hn : 0 < n) (hx : 0 < x.length) :
    spreadTime n c (spreadCell c x)+1+20*v.length ≤ 20*(spreadBlock n c x v).length := by
  have hc : c ≤ c*x.length := Nat.le_mul_of_pos_right _ hx
  have h : (spreadCell c x).length ≤ c*x.length := by
    by_cases hz : c = 0
    · simp [spreadCell,hz]
    · simpa only [spreadCell,if_neg hz] using
        Nat.le_mul_of_pos_left x.length (Nat.pos_of_ne_zero hz)
  have he : c*(spreadCell c x).length = c*x.length := by
    by_cases hz : c = 0 <;> simp [spreadCell,hz]
  have hw : c*x.length ≤ n*(c*x.length) := Nat.le_mul_of_pos_left _ hn
  simp only [spreadTime,spreadCost,spreadTicks,spreadBlock,spreadRow,
    List.length_append,List.length_cons,List.length_nil,spread_length,he]
  simp only [Nat.mul_add,Nat.mul_left_comm c 6,Nat.mul_left_comm n 6,he]
  omega

theorem spread_empty (n c : ℕ) (x v : Tape) :
    spreadBlock n c (spreadCell c x) v = spreadBlock n c x v := by
  by_cases hz : c = 0
  · simp [spreadBlock,spreadRow,hz,spreadCopies]
  · rw [spreadCell,if_neg hz]

theorem spread_charge (n c : ℕ) (x y : Tape)
    (hn : 0 < n) (hx : 0 < x.length) (hy : 0 < y.length) :
    spreadWork n c (spreadCell c x) (spreadCell c y)+1 ≤
      20*(spreadBlock n c x (spreadBlock n c y [])).length := by
  have a := spread_rate n c x (spreadBlock n c y []) hn hx
  have b := spread_rate n c y [] hn hy
  unfold spreadWork
  omega

#print axioms spread_rate
#print axioms spread_empty
#print axioms spread_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
