import CorrelationClustering.AstraDeviceBudActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def stemBits (xs : Tape) := if xs = [] then [true] else xs

theorem stem_rounds (n : ℕ) : (stemBits n.bits).length = rounds n := by
  by_cases hn : n = 0
  · subst n
    simp [stemBits,rounds]
  · have h := Nat.pos_of_ne_zero hn
    have ne : n.bits ≠ [] := by
      intro e
      have g := Nat.size_eq_bits_len n
      rw [e,List.length_nil] at g
      exact (Nat.size_pos.mpr h).ne g
    rw [stemBits,if_neg ne,Nat.size_eq_bits_len,count_rounds h]

theorem stem_range (n x : ℕ) :
    ((List.range n).filter fun i => decide ((i+1)*(i+1) ≤ x)).length = min x.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : (n+1)*(n+1) ≤ x
    · have a := Nat.le_sqrt.mpr h
      simp only [List.filter_cons,h,decide_true,if_true,List.filter_nil,List.length_cons,List.length_nil]
      omega
    · have a := mt Nat.le_sqrt.mp h
      simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,if_false,List.filter_nil,List.length_nil]
      omega

theorem stem_clip (n B Z : ℕ) :
    min (threshold (min B n) Z 1) n = min (threshold B Z 1) n := by
  by_cases h : B ≤ n
  · rw [min_eq_left h]
  rw [min_eq_right (le_of_not_ge h)]
  by_cases z : Z = 0
  · simp [threshold,z]
  have low (b : ℕ) (hb : n ≤ b) : n ≤ threshold b Z 1 := by
    rw [threshold,pow_one,pow_two,Nat.le_sqrt]
    exact (Nat.mul_le_mul hb hb).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z))
  rw [min_eq_right (low n le_rfl),min_eq_right (low B (le_of_not_ge h))]

def stemTally (n B Z : ℕ) :=
  ((List.range n).filter fun i => decide ((i+1)*(i+1) ≤ B*B*Z)).length

theorem stem_threshold (n B Z : ℕ) :
    stemTally n (min B n) Z = min (thresholdWord B Z 1).1 n := by
  rw [stemTally,stem_range,thresholdWord_eq,← stem_clip n B Z,threshold,pow_one,pow_two]

#print axioms stem_rounds
#print axioms stem_range
#print axioms stem_clip
#print axioms stem_threshold
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
