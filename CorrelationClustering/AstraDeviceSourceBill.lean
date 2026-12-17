import CorrelationClustering.AstraDeviceMarshalRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem children_length (tab : RetainTable n) (a : Tape) :
    (childRecords tab a).length ≤ (commonPool tab).length+1+a.length := by
  induction tab with
  | nil => simp [commonPool,childRecords,Nat.add_comm]
  | cons p tab ih =>
    obtain ⟨P,b⟩ := p
    rw [childRecords,commonPool,List.length_cons,List.length_append,protect_length,
      List.length_cons,protect_length,protect_length]
    omega

#print axioms children_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem passes_length (ps : List (GridPass n)) :
    (passRecords ps).length ≤ (passStream (ps.map passPrefix)).length := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [passRecords,List.length_cons,List.length_append,protect_length,List.map_cons,passStream,
      List.length_cons,protect_length,passPrefix,protect_length,protect_length,List.length_reverse]
    omega

#print axioms passes_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem records_length (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) :
    (sourceRecords ps U tab).length ≤ readerCost ps tab := by
  have h := children_length tab (passRecords ps)
  have g := passes_length ps
  unfold sourceRecords inputRecords readerCost ingestCost marshalCost
  rw [protect_length,protect_length,List.length_reverse,
    show (packedMask U).length = n by simp [packedMask],
    show (wordBits (n := n) none).length = labelWidth n by exact field_length _ _]
  omega

#print axioms records_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem reader_charge (k w t s b : ℕ) (hn : 0 < n) (hk : 0 < k) (hb : b ≤ n)
    (hw : w ≤ n+1) (ht : t ≤ 18*(n+2)^3) (hs : s ≤ 1+k*(38*(n+2)^3)) :
    2*w+1+(2*n+1+(t+b*(n+1)+1))+1+(1+(2*s+k*(2*n+1)+n+1))+1 ≤ passBudget n * k := by
  calc
    _ ≤ 2*(n+1)+1+(2*n+1+(18*(n+2)^3+n*(n+1)+1))+1+
          (1+(2*(1+k*(38*(n+2)^3))+k*(2*n+1)+n+1))+1 := by gcongr
    _ ≤ _ := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      unfold passBudget
      simp only [Nat.succ_eq_add_one]
      ring_nf
      omega

#print axioms reader_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem source_bill (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (hn : 0 < n) (len : tab.length ≤ n) (pos : 0 < ps.length) :
    (sourceRecords ps U tab).length ≤ readerCost ps tab ∧
    readerCost ps tab + 1 ≤ passBudget n * ps.length := by
  let c : Fin n := ⟨0,hn⟩
  obtain ⟨p,_⟩ := List.exists_mem_of_ne_nil ps (List.ne_nil_of_length_pos pos)
  have size := prefix_size p tab c len
  refine ⟨records_length ps U tab,?_⟩
  exact reader_charge _ _ _ _ _ hn pos len (Nat.size_le.mpr Nat.lt_two_pow_self)
    (by omega) (shared_stream ps tab c len)

#print axioms source_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
