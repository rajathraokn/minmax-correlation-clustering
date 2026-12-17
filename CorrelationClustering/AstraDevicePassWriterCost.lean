import CorrelationClustering.AstraDevicePassCraftRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pass_item_bound (p : GridPass n) :
    passItemTime (packedMask p.2,p.1.val.rows.map (wireRow id)) (passTail n) ≤ 32*(n+2)^2 := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have g := (craft_lengths (p.1.val.rows.map (wireRow id)) (passTail n) []).2
  rw [passTail,close_wires,List.append_nil] at g
  have s := centre_source p
  unfold centreRow at s
  rw [s] at g
  have len : (passTail n).length = 1+labelWidth n := by
    simp [passTail,rowInput,framed,wordBits,field_length,add_comm]
  unfold passTail at len
  rw [len] at g
  simp only [passItemTime,packedMask,List.length_map,List.length_finRange,passTail,len]
  nlinarith [Nat.mul_le_mul_left n w]

#print axioms pass_item_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pass_list_bound (ps : List (GridPass n)) :
    blocksTime (passBlocks ps) (passTail n) ≤ passListTime ps ∧
    passListTime ps ≤ ps.length * (32*(n+2)^2) := by
  induction ps with
  | nil => exact ⟨le_rfl,Nat.zero_le _⟩
  | cons p ps ih =>
    have h := pass_item_bound p
    have le (b : RowBlock) : blockTime b (passTail n) ≤ passItemTime b (passTail n) := by
      unfold blockTime passItemTime; omega
    simp only [blocksTime,passBlocks,passListTime,List.map_cons,List.sum_cons,
      List.length_cons,Nat.succ_mul ps.length] at ih ⊢
    exact ⟨Nat.add_le_add (le _) ih.1,by omega⟩

#print axioms pass_list_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pass_writer_charge (hn : 0 < n) (ps : List (GridPass n)) (K : ℕ)
    (cap : K = passBudget n * ps.length) (pos : passBudget n ≤ K) :
    (blocksFeed (passBlocks ps) [false]).length ≤ K+1 ∧ passWriterCost ps+1 ≤ 2*K := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have len : (passTail n).length = 1+labelWidth n := by
    simp [passTail,rowInput,framed,wordBits,field_length,add_comm]
  have c : 32*(n+2)^2 ≤ passBudget n := by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have e : 2*(1+labelWidth n)+3 ≤ passBudget n := by
    nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have d := Nat.mul_le_mul_left ps.length c
  rw [Nat.mul_comm ps.length (passBudget n),← cap] at d
  have h := pass_list_bound ps
  have g := (craft_bounds (passBlocks ps) (passTail n) [] [false]).1
  rw [List.length_cons,List.length_nil] at g
  unfold passWriterCost
  omega

#print axioms pass_writer_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
