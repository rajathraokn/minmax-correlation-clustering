import CorrelationClustering.AstraDeviceSplitRoom

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem choice_room (hn : 0 < n) (k : ℕ) (pos : 0 < k) :
    let l := labelWidth n
    16*n + n*(6*l+11)+n*(2*l+1)+5*l+25 ≤ passBudget n*k := by
  intro l
  have h : l ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  apply le_trans _ (Nat.le_mul_of_pos_right (passBudget n) pos)
  apply le_trans (b := 16*n+n*(6*(n+1)+11)+n*(2*(n+1)+1)+5*(n+1)+25)
  · gcongr
  unfold passBudget
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one]
  ring_nf
  omega

#print axioms choice_room
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem split_charge (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (Q H : Finset (Fin n)) (r : Bool) (g : Fin n → Fin n) (z : Tape)
    (hn : 0 < n) (pos : 0 < ps.length) :
    let f := (retainCodes (List.nodup_finRange n) U ps tab).1
    let b := blank (ps.map viewPass)
    let rows := splitRows r f b g
    let v := returned r g (List.finRange n) []
    keyTime r f z+1+(findTime rows+z.length+2)+decisionSize Q H U f b z v ≤
      4*(passBudget n*ps.length)+6*z.length := by
  intro f b rows v
  have a : findTime rows ≤ passBudget n*ps.length :=
    seek_time _ hn _ pos (split_width ps U tab b g r)
  have c := choice_room hn ps.length pos
  have s := decision_size r Q H U f b g z
  have h := choose_bill r f (List.finRange n)
  rw [List.length_finRange] at h
  have w : 5*(gridTape f).length+6 ≤ passBudget n*ps.length := grid_output_bill ps U tab hn pos
  unfold gridTape at s w
  dsimp only [keyTime,setupTime,v]
  omega

#print axioms split_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
