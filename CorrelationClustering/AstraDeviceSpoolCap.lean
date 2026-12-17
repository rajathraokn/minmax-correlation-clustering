import CorrelationClustering.AstraDeviceSpoolBlock

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem spool_stage (read : Query (Fin n)) (U T : Finset (Fin n)) (k L j : ℕ) (z : Tape) :
    let a := sweepRounds k L (packedMask U) (stretchRows (denseRows read)) j (packedMask T,z)
    a.1.length = n ∧ a.2.length = j*spoolStride n + z.length := by
  induction j generalizing T z with
  | zero => simp [sweepRounds,packedMask]
  | succ j ih =>
    rw [sweepRounds,sweep_round]
    refine ⟨(ih _ _).1,?_⟩
    rw [(ih _ _).2,spool_block,Nat.succ_mul,Nat.add_assoc]

theorem spool_cap {j c : ℕ} (hj : j ≤ c) (hn : n ≤ c) :
    2*(4*n)+1+(j*spoolStride n+1) ≤ 24*(c+1)^3 := by
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold spoolStride
  calc
    _ ≤ 2*(4*c)+1+(c*(c*(4*(c+1)+2)+2*c+3)+1) := by gcongr; omega
    _ ≤ _ := by nlinarith [Nat.zero_le (c^3),Nat.zero_le (c^2)]

#print axioms spool_stage
#print axioms spool_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
