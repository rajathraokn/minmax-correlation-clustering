import CorrelationClustering.AstraLinkPass

namespace CorrelationClustering.Astra.Exec.Bits

/-- Determine the address width from the actual tapes. Each step charges
for visiting the payload, sizing the operands and adding the lengths. -/
def massScan : List StreamBits → ℕ × ℕ
  | [] => (0,0)
  | s::ss =>
    let t := massScan ss
    let w := max s.length.size t.1.size
    let z := adc w s.length t.1 0
    (z.1,t.2+(s.length+2*w+z.2+1))

theorem massScan_spec (ss : List StreamBits) {w : ℕ} (h : massBits ss < 2^w) :
    (massScan ss).1 = massBits ss ∧
    (massScan ss).2 ≤ massBits ss + ss.length*(3*w+1) := by
  induction ss with
  | nil => simp [massScan,massBits]
  | cons s ss ih =>
    have len : massBits (s::ss) = s.length + massBits ss := by simp [massBits]
    rw [len] at h
    obtain ⟨eq,le⟩ := ih (by omega)
    let k := max s.length.size (massBits ss).size
    have cap : k ≤ w := max_le (Nat.size_le.mpr (by omega)) (Nat.size_le.mpr (by omega))
    have step := adc_spec k s.length (massBits ss) 0 (Nat.size_le.mp (le_max_left _ _))
      (Nat.size_le.mp (le_max_right _ _)) (by decide)
    unfold k at step cap
    simp only [massScan,eq,step,add_zero,len,List.length_cons,Nat.succ_mul ss.length]
    exact ⟨trivial,by omega⟩

def dynamicPass (ss : List StreamBits) :=
  let m := massScan ss
  let z := passes m.1.size 0 ss
  (z.1,m.2+m.1.size+z.2)

theorem dynamicPass_spec (ss : List StreamBits) {w : ℕ} (room : massBits ss < 2^w) :
    (dynamicPass ss).1 = ss.map some ∧
    (dynamicPass ss).2 ≤ (massBits ss + ss.length)*(2*(chainFee w+w)) := by
  obtain ⟨eq,cost⟩ := massScan_spec ss room
  have fit : 0 + massBits ss < 2^(massBits ss).size := by
    rw [zero_add]
    exact Nat.size_le.mp le_rfl
  obtain ⟨same,le⟩ := passes_spec _ _ _ fit
  have small := Nat.size_le.mpr room
  have scale : chainFee (massBits ss).size + (massBits ss).size ≤ chainFee w+w := by
    unfold chainFee
    omega
  have setup : (massScan ss).2 + (massBits ss).size ≤
      (massBits ss + ss.length)*(chainFee w+w) := by
    have self : (massBits ss).size ≤ massBits ss := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold chainFee
    nlinarith
  simp only [dynamicPass,eq]
  rw [two_mul,Nat.mul_add]
  exact ⟨same,Nat.add_le_add setup (le.trans (Nat.mul_le_mul_left _ scale))⟩

#print axioms massScan_spec
#print axioms dynamicPass_spec
end CorrelationClustering.Astra.Exec.Bits
