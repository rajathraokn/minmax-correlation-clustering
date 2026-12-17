import CorrelationClustering.AstraDeviceMatrixRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- A single pass with generated labels, independent of startWord and of
the sourceGrid schedule. The child table can be any table with at most n entries. -/
theorem matrix_pass (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ)
    (U P : Finset (Fin n)) (cs : List (Fin n)) (i L : ℕ)
    (tab : RetainTable n) (len : tab.length ≤ n) :
    let p : GridPass n := ((sourceLabels (List.finRange n) get cs i L).1,P)
    let f := (retainCodes (List.nodup_finRange n) U [p] tab).1
    MatrixBound get u (sourceRecords [p] U tab) U f (blank [viewPass p])
      ((5*n+16)*passBudget n) := by
  intro p f
  obtain ⟨a,scan,bill⟩ := pass_entry get U p L ⟨cs,i,rfl⟩
  have one (c : Fin n) : ∃ t ≤ 65*(9*(128*(n+2)^2+5*a c)+6*(n+2)^2+5)+630*(n+2)^3,
      RecordTrace p U c tab t := by
    obtain ⟨_,b,r⟩ := query_entry p U c rfl (scan c)
    obtain ⟨_,d,s⟩ := clean_entry p U c r
    obtain ⟨j,e,h⟩ := record_run p U c tab len s
    exact ⟨j,by omega,h⟩
  choose t bound run using one
  have row : (∑ c, t c) ≤ 12355*passBudget n := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun c _ => bound c)).trans
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,← Finset.mul_sum]
    unfold passBudget at *
    nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4)]
  have pos : 0 < [p].length := by simp
  obtain ⟨b,br,bb⟩ := prep_calls [p] U tab len (fun _ => t) (by
    intro q h c
    rw [List.mem_singleton.mp h]
    exact run c)
  simp only [List.map_singleton,List.sum_singleton,List.length_singleton,mul_one] at bb
  obtain ⟨j,cost,r⟩ := row_write [p] U tab len pos b br
  obtain ⟨sizeIn,fee⟩ := source_bill [p] U tab hn len pos
  have share := shared_bill [p] tab hn len pos
  have out := grid_output_bill [p] U tab hn pos
  have heavy := heavy_bill [p] U tab hn pos
  simp only [List.length_singleton,mul_one] at cost fee share out heavy
  have le : passBudget n ≤ (5*n+16)*passBudget n := Nat.le_mul_of_pos_left _ (by omega)
  have short : (sourceRecords [p] U tab).length ≤ (5*n+16)*passBudget n := by omega
  have total : readerCost [p] tab+1+(sharedCost [p] tab+1+j) ≤
      1235522*((5*n+16)*passBudget n) := by
    have e := Nat.mul_le_mul_left (4*(5*n+16)) (Nat.mul_le_mul_left 5 row)
    nlinarith [Nat.zero_le (n*passBudget n)]
  have call := grid_call (source_space short total (source_grid [p] U tab _ j r)) (out.trans le)
  apply matrix_pack get u [p] U tab f _ _ short
  apply pack_grid get u _ U f _ _ short
  · apply heavy_grid [p] U tab f _ _ short call
    · change heavyTime f+1 ≤ 2*passBudget n at heavy
      nlinarith [Nat.zero_le (n*passBudget n)]
    · intro c
      simp only [f,retainCodes,retainRow,blank,List.length_map,List.length_singleton]
  · simpa only [mul_one] using pack_bill get u 1 hn (by decide)

#print axioms matrix_pass
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
