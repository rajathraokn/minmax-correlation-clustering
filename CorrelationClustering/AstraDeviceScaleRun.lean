import CorrelationClustering.AstraDeviceScale

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def digitTime : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, x => digitTime w (x/2) + (3*(x/2)+3)

theorem scale_digits (w x : ℕ) (h : x < 2^w) (a z v : Tape) :
    drive scaleTable (digitTime w x) (.next,a,[false],z,(Bits.field w x).reverse ++ v) =
      some (.next,a,unary x ++ [false],z,v) := by
  induction w generalizing x v with
  | zero =>
    rw [pow_zero] at h
    rw [show x = 0 by omega]
    rfl
  | succ w ih =>
    rw [pow_succ] at h
    let b := decide (x%2=1)
    have e : 2*(x/2)+b.toNat = x := by
      by_cases r : x%2=1 <;> simp [b,r] <;> omega
    rw [digitTime,Bits.field,List.reverse_cons,List.append_assoc,List.singleton_append,
      drive_join _ (ih (x/2) (by omega) (b::v))]
    simpa only [e] using scale_step b (x/2) a z v

#print axioms scale_digits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem scale_shift (k x : ℕ) (a z : Tape) :
    drive scaleTable (3*(2^k*x-x+k))
      (.next,a,unary x ++ [false],z,List.replicate k false) =
      some (.next,a,unary (2^k*x) ++ [false],z,[]) := by
  induction k generalizing x with
  | zero => simp [drive]
  | succ k ih =>
    have e : 2^(k+1)*x = 2^k*(2*x) := by ring
    have le : x ≤ 2^k*(2*x) := by
      exact le_trans (by omega : x ≤ 2*x) (Nat.le_mul_of_pos_left _ (by positivity))
    have l : 2*x ≤ 2^k*(2*x) := Nat.le_mul_of_pos_left _ (by positivity)
    rw [e,show 3*(2^k*(2*x)-x+(k+1)) = 3*x+3+3*(2^k*(2*x)-2*x+k) by omega,
      List.replicate_succ,drive_join _ (scale_step false x a z (List.replicate k false))]
    exact ih (2*x)

#print axioms scale_shift
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def scaleTape (Z : ℕ) := protect (Bits.field Z.size Z) []
def scaleTime (Z : ℕ) :=
  15+(2*Z.size+1)+digitTime Z.size Z+3*(2^14*Z-Z+14)+1

theorem scale_run (Z k : ℕ) (a z : Tape) :
    Stops scaleTable (.pad 14,a,scaleTape Z,z,[])
      (.done,a,unary (128*(scaleWord k Z).1.1) ++ [false],z,[]) (scaleTime Z) := by
  rw [scaleWord_eq]
  have e : 128*(128*Z) = 2^14*Z := by ring
  change Stops scaleTable _ (.done,a,unary (128*(128*Z)) ++ [false],z,[]) _
  rw [e]
  have g := scale_scan (Bits.field Z.size Z) a z (List.replicate 14 false)
  rw [field_length] at g
  have d := scale_digits Z.size Z (Nat.size_le.mp le_rfl) a z (List.replicate 14 false)
  refine ⟨?_,rfl⟩
  unfold scaleTime scaleTape
  rw [Nat.add_assoc 15,Nat.add_assoc 15,Nat.add_assoc 15,
    drive_join _ (scale_pad _ _ _),Nat.add_assoc,Nat.add_assoc,drive_join _ g,
    drive_join _ d,
    drive_join _ (scale_shift 14 Z a z)]
  rfl

#print axioms scale_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem scale_time (Z : ℕ) :
    (scaleTape Z).length ≤ scaleTime Z ∧ scaleTime Z+1 ≤ 49160*Z+61 := by
  have cost (w x : ℕ) : digitTime w x ≤ 3*(x+w) := by
    induction w generalizing x with
    | zero => simp [digitTime]
    | succ w ih =>
      rw [digitTime]
      have := ih (x/2)
      omega
  have l : Z.size ≤ Z := Nat.size_le.mpr Nat.lt_two_pow_self
  have := cost Z.size Z
  unfold scaleTape scaleTime
  rw [protect_length,field_length,List.length_nil]
  norm_num
  omega

#print axioms scale_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
