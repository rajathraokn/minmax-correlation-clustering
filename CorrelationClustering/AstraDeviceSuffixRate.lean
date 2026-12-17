import CorrelationClustering.AstraDeviceDepthMatrixFeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem suffix_rate (read : Query (Fin n)) (S : Finset (Fin n)) (B r countIn Z s : ℕ)
    (hk : countIn ≤ n+Z) :
    let k := (startWord n r).1.1
    let E := (Mix.execute (List.finRange n) B k 2 S countIn Z read).2
    let D := depthBound n k E s
    let T₀ := 4050*D+356*(s+passBudget n)+58+11*n+13
    let T₁ := 14*n+35+4*(2*(s+passBudget n)+8*T₀)+T₀
    2*passBudget n+24*s+T₁ ≤ 133651*D ∧ 2*(s+passBudget n) ≤ D := by
  intro k E D T₀ T₁
  let m := (count countIn Z).1
  let H := radixSize read m k Z
  have e := indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S countIn Z read (by simpa using hk)
  have he : H^6 ≤ E := by
    unfold E
    rw [← e]
    exact radix_charge read B k countIn Z 1 S
  have size : n+2 ≤ E := (radix_pass read m k Z).1.trans
    ((Nat.le_self_pow (by decide : 6 ≠ 0) H).trans he)
  have pos : 0 < k := by unfold k; rw [(startWord_spec n r).1]; exact Nat.succ_pos _
  have bill : passBudget n ≤ 126*E :=
    (Nat.le_mul_of_pos_right _ pos).trans
      ((Nat.le_mul_of_pos_left _ (show 0 < 5*n+16 by omega)).trans
        ((radix_pass read m k Z).2.2.trans (Nat.mul_le_mul_left 126 he)))
  have grow : E ≤ (524288*(k+1))^6*E := Nat.le_mul_of_pos_left E (by positivity)
  have cap : 800000000000000*(E+s+1) ≤ D := by
    unfold D depthBound
    exact Nat.mul_le_mul_left _ (by omega)
  unfold T₁ T₀
  omega

#print axioms suffix_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
