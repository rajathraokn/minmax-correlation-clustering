import CorrelationClustering.AstraDeviceDenseStart

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem dense_width (read : Query (Fin n)) (m k Z : ℕ) :
    ∀ q ∈ denseRows read, digits q ≤ radixSize read m k Z := by
  let xs := List.finRange n
  let d := (readMatrix xs read).1
  have eq := congrArg Prod.fst (meterMatrix_spec xs read).1
  have h : widest d (xs.product xs) ≤ radixSize read m k Z := by
    rw [radixSize,(measuredRoom_spec (fun i => List.mem_finRange i) read m k Z).1]
    exact (le_max_right _ _).trans (le_max_right _ _)
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have a : ((meterMatrix (List.finRange n) read).1 p.1 p.2).1 = d p.1 p.2 :=
    congrFun (congrFun eq p.1) p.2
  rw [a]
  exact (widest_le d _ _).mp h p hp

theorem dense_wire (qs : List ℚ) (H : ℕ) (size : ∀ q ∈ qs, digits q ≤ H) :
    (UnitBox.wireRow qs).length ≤ qs.length*(6*H+8) := by
  induction qs with
  | nil => simp [UnitBox.wireRow]
  | cons q qs ih =>
    have h := size q List.mem_cons_self
    have t := ih (fun x hx => size x (List.mem_cons_of_mem q hx))
    unfold digits at h
    rw [UnitBox.wireRow,List.length_cons,reply_pair,protect_length,
      UnitBox.wireRat,reply_pair,protect_length,List.length_cons,Nat.size_eq_bits_len,
      Nat.size_eq_bits_len,List.length_cons,Nat.succ_mul qs.length]
    omega

def denseCap (k K Z n : ℕ) (qs : List ℚ) :=
  flagCap k K Z n (UnitBox.wireRow qs).length

theorem dense_cap (read : Query (Fin n)) (k K Z : ℕ) (hk : K ≤ n+Z) :
    denseCap k K Z n (denseRows read) ≤ radixSize read (count K Z).1 k Z ^ 6 := by
  let H := radixSize read (count K Z).1 k Z
  have hn : 16*((List.finRange n).length+1) ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  rw [List.length_finRange] at hn
  have w := dense_wire _ H (dense_width read (count K Z).1 k Z)
  have size : (denseRows read).length = n*n := by
    rw [denseRows,matrixValues,List.length_map]
    change ((List.finRange n) ×ˢ (List.finRange n)).length = n*n
    rw [List.length_product,List.length_finRange]
  rw [size] at w
  have hl : n*n*(6*H+8) ≤ H*H*(7*H) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h3 : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have grow : 8*H^3 ≤ H^6 := by
    rw [show 6 = 3+3 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold denseCap
  apply (flag_cap read k K Z _ hk).trans
  change H + _ ≤ H^6
  rw [show H*H*(7*H) = 7*H^3 by ring] at hl
  omega

#print axioms dense_width
#print axioms dense_wire
#print axioms dense_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
