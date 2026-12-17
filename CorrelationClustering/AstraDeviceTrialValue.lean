import CorrelationClustering.AstraDeviceDepthTally

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Add one for every trial, and a second unit for each initial failure.
    At the end the accumulator is m plus the index of the first hit. -/
def trialValue : Bool → ℕ → Tape → ℕ
  | pending,j,[] => if pending then 0 else 2*j+1
  | pending,j,b::bs =>
    if pending && !b then trialValue true (j+2) bs else trialValue false (j+1) bs

theorem trial_hit (bs : Tape) (j : ℕ) :
    trialValue false j bs = 2*(j+bs.length)+1 := by
  induction bs generalizing j with
  | nil => simp [trialValue]
  | cons b bs ih =>
    simp [trialValue,ih]
    omega

def trialBits (p : ℕ → (Bool × ℕ) × ℕ) (js : List ℕ) := js.map fun i => (p i).1.1

theorem trial_scan (p : ℕ → (Bool × ℕ) × ℕ) (js : List ℕ) (j : ℕ)
    (h : ∀ i : Fin js.length, js[i.val] = 2*(j+js.length+i.val)+1) :
    trialValue true j (trialBits p js) = (meterScan p js).1.1.1.getD 0 := by
  induction js generalizing j with
  | nil => rfl
  | cons a js ih =>
    have head := h ⟨0,by simp⟩
    simp only [List.getElem_cons_zero,List.length_cons,add_zero] at head
    have tail (i : Fin js.length) : js[i.val] = 2*(j+2+js.length+i.val)+1 := by
      have e := h ⟨i.val+1,by simp⟩
      simp only [List.getElem_cons_succ,List.length_cons] at e
      omega
    rw [show trialBits p (a::js) = (p a).1.1::trialBits p js from rfl,trialValue,meterScan]
    cases (p a).1.1
    · exact ih (j+2) tail
    · simp [trial_hit,trialBits]
      omega

theorem trial_ticks (p : ℕ → (Bool × ℕ) × ℕ) (m : ℕ) :
    trialValue true 0 (trialBits p (ticks m)) = (meterScan p (ticks m)).1.1.1.getD 0 := by
  apply trial_scan
  intro i
  simp [ticks,midpoint_spec]

#print axioms trial_hit
#print axioms trial_scan
#print axioms trial_ticks
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
