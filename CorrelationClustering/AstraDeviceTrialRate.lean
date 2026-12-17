import CorrelationClustering.AstraDeviceTrialRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem trial_rate (c : ℕ) (w : Bool) (j : ℕ) (bs : Tape) :
    trialTime c w j bs ≤ (bs.length+1)*(12*(j+2*bs.length)+16) := by
  have cost (i : ℕ) : trialInc i ≤ 6*i+7 := by
    have a : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
    have b : (i+1).size ≤ i+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold trialInc
    omega
  induction bs generalizing w j with
  | nil =>
    have : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [trialTime,trialEnd,List.length_nil,one_mul]
    split <;> omega
  | cons b bs ih =>
    rw [trialTime,List.length_cons,Nat.succ_mul (bs.length+1)]
    have cap (u : Bool) (k : ℕ) (h : k ≤ j+2) :
        trialTime c u k bs ≤ (bs.length+1)*(12*(j+2*(bs.length+1))+16) :=
      (ih u k).trans (Nat.mul_le_mul_left _ (by omega))
    have h := cap true (j+2) le_rfl
    have e := cap false (j+1) (by omega)
    have g := cost j
    have a := cost (j+1)
    split <;> omega

theorem trial_cap (read : Query (Fin n)) (c m k Z : ℕ) (bs : Tape) (len : bs.length = m) :
    trialTime c true 0 bs+1+1 ≤ radixSize read m k Z ^ 6 := by
  have h : 16*(m+1) ≤ radixSize read m k Z := (le_max_right _ _).trans (le_max_left _ _)
  have g : (16*(m+1))^2 ≤ radixSize read m k Z ^ 6 :=
    (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply le_trans _ g
  have e := trial_rate c true 0 bs
  rw [len] at e
  nlinarith

#print axioms trial_rate
#print axioms trial_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
