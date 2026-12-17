import CorrelationClustering.AstraDeviceRecordBuild

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)

theorem pair_charge (hn : 0 < n) (fb : identityDefaults tab) :
    pairTime ps tab ≤ 3*(sourceRecords ps U tab).length+
      2*((passTail n).length+(idTail n).length)+1 := by
  have a := (craft_bill (passBlocks ps) (passTail n) [] [] []).2
  have b := (craft_bill (childBlocks tab) (idTail n) (passRecords ps) [] []).2
  rw [craft_passes,List.length_nil] at a
  rw [craft_children hn tab fb] at b
  unfold pairTime sourceRecords inputRecords
  rw [protect_length,protect_length]
  omega

#print axioms pair_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)

theorem stream_charge (z : Tape) :
    (recordStream ps U tab z).length ≤ pairTime ps tab+2*n+1+z.length := by
  let s := protect (packedMask U) z
  have a := (craft_bill (passBlocks ps) (passTail n) [] []
    (blocksFeed (childBlocks tab) (false::s))).1
  have b := (craft_bill (childBlocks tab) (idTail n) [] [] s).1
  have e : s.length = 2*n+1+z.length := by
    unfold s
    rw [protect_length,show (packedMask U).length = n by simp [packedMask]]
  rw [List.length_nil] at a b
  unfold pairTime
  change (blocksFeed (passBlocks ps) (false::blocksFeed (childBlocks tab) (false::s))).length ≤ _
  omega

#print axioms stream_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem tail_charge (hn : 0 < n) :
    addressTime n+7*n+6*labelWidth n+19+6*((passTail n).length+(idTail n).length)
      ≤ passBudget n := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold addressTime countCost passTail idTail
  rw [dif_pos hn]
  simp only [rowInput,List.length_append,wire_length,wireSize,List.length_nil,
    List.length_map,List.length_finRange,wordBits,field_length]
  apply le_trans (b := 8*n*(n+1)+9*n+6*(n+1)+9+1+(n+1+(n*(9*(n+1)+5)+1))+
    7*n+6*(n+1)+19+6*((0*(2*(n+1)+1)+1+(n+1+0))+(n*(2*(n+1)+1)+1+(n+1+0))))
  · gcongr
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold passBudget
  rw [Nat.succ_eq_add_one]
  ring_nf
  omega

#print axioms tail_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)

theorem record_charge (hn : 0 < n) (fb : identityDefaults tab) (z : Tape) :
    recordTime ps U tab z + 1 ≤ 9*(sourceRecords ps U tab).length+passBudget n+2*z.length := by
  have a := pair_charge ps U tab hn fb
  have b := stream_charge ps U tab z
  have c := tail_charge hn
  unfold recordTime tailsTime
  omega

#print axioms record_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
