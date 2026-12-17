import CorrelationClustering.AstraDeviceDepthTwo

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def radixSize (read : Query (Fin n)) (m k Z : ℕ) :=
  let xs := List.finRange n
  (measuredRoom xs (meterMatrix xs read).1 m k Z).1

theorem radix_charge (read : Query (Fin n)) (B k countIn Z s : ℕ) (S : Finset (Fin n)) :
    radixSize read (count countIn Z).1 k Z ^ 6 ≤
      (indexedExecute (List.finRange n) B k (s+1) S countIn Z read).2 := by
  rw [indexedExecute]
  simp only [radixSize,indexedLayer,reserve]
  omega

theorem radix_light (read : Query (Fin n)) (m k Z : ℕ) :
    radixSize read 0 k (scaleWord k Z).1.2.1 ≤ (524288*(k+1))*radixSize read m k Z := by
  let H := radixSize read m k Z
  let xs := List.finRange n
  let top := (widestRead (meterMatrix xs read).1 (xs.product xs)).1
  have a : max (16*(xs.length+1)) (16*(m+1)) ≤ H := le_max_left _ _
  have b : max (524288*(k+1)*(Z+1)) top ≤ H := le_max_right _ _
  have e := (le_max_left _ _).trans b
  have g : lightZ k Z + 1 ≤ H := by unfold lightZ; nlinarith
  have one : H ≤ (524288*(k+1))*H := Nat.le_mul_of_pos_left _ (by omega)
  rw [scaleWord_eq]
  refine max_le (le_trans ?_ one) (max_le ?_ ((le_max_right _ _).trans (b.trans one)))
  · exact (max_le_max le_rfl (Nat.mul_le_mul_left 16 (by omega))).trans a
  · exact Nat.mul_le_mul_left _ g

theorem radix_pass (read : Query (Fin n)) (m k Z : ℕ) :
    let H := radixSize read m k Z
    n+2 ≤ H ∧ k ≤ H ∧ (5*n+16)*(passBudget n*k) ≤ 126*H^6 := by
  intro H
  have a : 16*((List.finRange n).length+1) ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  rw [List.length_finRange] at a
  have b : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have f : 524288*(k+1) ≤ H := (Nat.le_mul_of_pos_right _ (Nat.succ_pos Z)).trans b
  have hk : k ≤ H := by omega
  have hn : n+2 ≤ H := by omega
  refine ⟨hn,hk,?_⟩
  unfold passBudget
  calc
    _ ≤ H*(H*(2*(63*H^3))*H) := Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 3)))) hk)
    _ = _ := by ring

#print axioms radix_charge
#print axioms radix_light
#print axioms radix_pass
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
