import CorrelationClustering.AstraDeviceChildFromMasks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_row_cost (s : Fitted n (Fin n)) :
    wordTime (s.val.rows.map (wireRow some)) ≤ n*(3*(labelWidth n+labelWidth n)+3) := by
  unfold wordTime
  rw [List.map_map]
  apply le_trans _ (Nat.mul_le_mul_right _ s.property)
  apply Words.sum_le_length
  intro i _
  simp only [Function.comp_apply,wireRow,List.length_append,field_length,le_refl]

#print axioms child_row_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_tail_size (P : Finset (Fin n)) (prev : RetainTable n) (z : Tape)
    (len : prev.length ≤ n) (hn : 0 < n) :
    (childTail P prev z).length ≤ passBudget n + z.length := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  let L := 3+n*(3*(labelWidth n+labelWidth n)+3)+(2*n+2)
  have bill : blocksTime (childBlocks prev) [] ≤ n*L := by
    unfold blocksTime childBlocks
    rw [List.map_map]
    apply le_trans _ (Nat.mul_le_mul_right _ len)
    apply Words.sum_le_length
    intro p _
    have c := child_row_cost p.2.1
    simp only [Function.comp_apply,blockTime,packedMask,List.length_map,List.length_finRange,
      List.length_nil,L]
    omega
  have g := (craft_bounds (childBlocks prev) [] [] z).1
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have cost : 2*n+1+n*L ≤ passBudget n := by
    unfold L
    nlinarith [Nat.mul_le_mul_left (n^2) w,Nat.zero_le (n^3),Nat.zero_le (n^2)]
  simp only [childTail,protect_length,List.length_reverse,packedMask,List.length_map,
    List.length_finRange]
  omega

#print axioms child_tail_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Only the older caller data remains outside this reservation.
The current mask, earlier siblings and the layer fields are charged. -/
theorem child_allowance (read : Query (Fin n)) (S U : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (Z u K : ℕ) (prev : RetainTable n) (z : Tape) (len : prev.length ≤ n)
    (hn : 0 < n) (cap : passBudget n ≤ K) :
    280*nodeCost read Z u K (layerSuffix S U p (childTail S prev z)) ≤
      560*nodeCost read Z u K []+2240*z.length := by
  have h := child_tail_size S prev z len hn
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have l : 3*n+1+(n*(2*labelWidth n+1)+(n+(2*labelWidth n+2))) ≤ passBudget n := by
    nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have k : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  simp only [nodeCost,layer_suffix,List.length_nil]
  omega

#print axioms child_allowance
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
