import CorrelationClustering.AstraHistoryFill

namespace CorrelationClustering.Astra.Exec.Bits.History
variable {σ : Type*}

abbrev Driver (σ : Type*) := (w : ℕ) → Controller w σ

/-- Concatenate the input streams, size the result, seed memory, then
allow a controller to read and overwrite arbitrary addresses. -/
def boot (ss : List Tape) (step : Driver σ) (k : ℕ) (s : σ) :=
  let bits := ss.flatten
  let w := bits.length.size
  let a := fill w 0 bits
  let t := simulate (step w) k s a.1
  (t.1,ss.length+2*bits.length+w+a.2+t.2)

def bootFee (l d w k : ℕ) :=
  l+2*d+w+(d*(2*w+2)+1)+(k*((d+k)*(w+1)+w+3)+1)

theorem boot_spec (ss : List Tape) (step : Driver σ) (k : ℕ) (s : σ) :
    let bits := ss.flatten
    let w := bits.length.size
    let a := ideal (step w) k s (contents 0 bits)
    let z := boot ss step k s
    z.1.1 = a.1 ∧ Holds a.2 z.1.2 ∧ z.1.2.length ≤ (bits.length+k)*(w+1) ∧
    z.2 ≤ bootFee ss.length bits.length w k := by
  intro bits w a z
  obtain ⟨ok,len,cost⟩ := fill_spec w 0 bits (by rw [zero_add]; exact Nat.size_le.mp le_rfl)
  have room : (fill w 0 bits).1.length+k*(w+1) ≤ (bits.length+k)*(w+1) := by
    rw [len,add_mul]
  obtain ⟨eq,h,space,time⟩ := simulate_spec (step w) k s ok room
  refine ⟨eq,h,space,?_⟩
  change ss.length+2*bits.length+w+(fill w 0 bits).2+_ ≤ _
  rw [cost]
  exact Nat.add_le_add_left time _

theorem bootFee_le {l d k H : ℕ} (big : 8 ≤ H) (size : d+l ≤ H) (fuel : k ≤ H) :
    bootFee l d d.size k ≤ H^4 := by
  have sm : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have a : bootFee l d d.size k ≤ bootFee H H H H := by unfold bootFee; gcongr <;> omega
  apply a.trans
  unfold bootFee
  have p := Nat.mul_le_mul_right (H^3) big
  have q := Nat.mul_le_mul_right (H^2) big
  have r := Nat.mul_le_mul_right H big
  nlinarith

#print axioms boot_spec
#print axioms bootFee_le
end CorrelationClustering.Astra.Exec.Bits.History
