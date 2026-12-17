import CorrelationClustering.AstraDeviceTouchReady

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem option_stream_length (p : Fin n → Option (Fin n)) (xs : List (Fin n)) (v : Tape) :
    (optionStream p xs v).length = xs.length*(2*labelWidth n+1)+v.length := by
  induction xs with
  | nil => simp [optionStream]
  | cons x xs ih =>
    rw [optionStream,protect_length,List.length_reverse,wordBits,field_length,ih,List.length_cons,
      Nat.succ_mul xs.length]
    omega

#print axioms option_stream_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def touchHeader (n : ℕ) (z : Tape) := unary n ++ (false::heavyWidth n z)
def optionFeed (p : Fin n → Option (Fin n)) (z : Tape) :=
  (optionStream p (List.finRange n) (touchHeader n z).reverse).reverse

def touchBuffer (f : Fin n → Fin n) (p : Fin n → Option (Fin n)) (z : Tape) :=
  optionFeed p z ++ (writtenIds ((List.finRange n).map f) []).reverse

theorem touch_size (f : Fin n → Fin n) (p : Fin n → Option (Fin n)) (z : Tape) :
    (touchBuffer f p z).length = 2*(n*(2*labelWidth n+1))+n+2*labelWidth n+2+z.length := by
  simp only [touchBuffer,optionFeed,List.length_append,List.length_reverse,option_stream_length,
    touchHeader,unary,List.length_replicate,heavyWidth,List.length_cons,List.length_finRange,
    written_length,List.length_map,List.length_nil]
  omega

#print axioms touch_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def touchBudget (n : ℕ) (z : Tape) := passBudget n+z.length

theorem touch_budget (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (z : Tape) (hn : 0 < n) :
    let a := bitPairs (maskBit U) (maskBit hit) (List.finRange n)
    let w := touchBuffer f p z
    let B := touchBudget n z
    4 ≤ B ∧ a.length+w.length ≤ B ∧ touchBuildTime n w ≤ B ∧ setupTime n z ≤ 4*B := by
  intro a w B
  have len : a.length = 3*n+1 := by simp only [a,hit_size,List.length_finRange]
  have h : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have cap : 7*(n*labelWidth n)+15*n+5*labelWidth n+18 ≤ passBudget n := by
    unfold passBudget
    nlinarith [Nat.mul_le_mul_left n h,Nat.zero_le (n^3),Nat.zero_le (n^4)]
  dsimp only [touchBuildTime,w,B,touchBudget,setupTime]
  rw [touch_size]
  rw [show n*(2*labelWidth n+1) = 2*(n*labelWidth n)+n by ring,
    show n*(3*labelWidth n+5) = 3*(n*labelWidth n)+5*n by ring]
  omega

#print axioms touch_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
