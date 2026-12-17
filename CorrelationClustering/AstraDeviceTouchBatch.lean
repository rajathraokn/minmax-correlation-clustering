import CorrelationClustering.AstraDeviceTouchQuery

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def touchQueries (U : Finset (Fin n)) (f : Fin n → Fin n) : List (Fin n) → Tape
  | [] => [false]
  | x::xs => true::maskBit U x::protect (touchWord f x) (touchQueries U f xs)

def optionStream (p : Fin n → Option (Fin n)) : List (Fin n) → Tape → Tape
  | [], v => v
  | x::xs, v => protect (wordBits (p x)).reverse (optionStream p xs v)

def touchKeys (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (xs : List (Fin n)) :=
  xs.map fun x => (x,touchKey U hit f p x)

theorem touch_batch (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (xs : List (Fin n)) (z v : Tape) :
    let t := protect (touchTable hit f) []
    let rows := touchKeys U hit f p xs
    ∃ i ≤ xs.length*touchCost n+1,
      Stops touchDriver (.inr .next,touchQueries U f xs,t,z,optionStream p xs v)
        (.inr .done,[],t,(keyQueries rows []).reverse ++ z,v) i := by
  induction xs generalizing z with
  | nil => exact ⟨1,by simp, rfl,rfl⟩
  | cons x xs ih =>
    intro t rows
    obtain ⟨i,hi,h⟩ := touch_query U hit f p x (touchQueries U f xs) z (optionStream p xs v)
    obtain ⟨j,hj,g⟩ := ih (logged (touchKey U hit f p x) (true::z))
    refine ⟨i+j,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul]
      omega
    · have e := stops_after h g
      simpa [rows,touchKeys,keyQueries,touchQueries,optionStream,protect,logged,t] using e

#print axioms touch_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem touch_cost (hn : 0 < n) :
    n*touchCost n+1 ≤ passBudget n := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have cap : touchCost n+1 ≤ 2*(63*(n+2)^3) := by
    unfold touchCost
    nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3)]
  have h := Nat.mul_le_mul_left n cap
  rw [Nat.mul_add,mul_one] at h
  unfold passBudget
  omega

#print axioms touch_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
