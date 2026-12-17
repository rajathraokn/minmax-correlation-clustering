import CorrelationClustering.AstraDeviceZipRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem seek_space (rows : BitRows n) (t : Tape) :
    (keyQueries rows t).length ≤ zipBill rows + t.length := by
  induction rows with
  | nil => simp [keyQueries,zipBill]; omega
  | cons p ys ih =>
    obtain ⟨i,x⟩ := p
    simp only [keyQueries,List.length_cons,protect_length,zipBill,List.map_cons,List.sum_cons] at ih ⊢
    omega

#print axioms seek_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem zip_cap (rows : BitRows n) (w : ℕ) (len : ∀ p ∈ rows, p.2.length ≤ w) :
    zipBill rows ≤ rows.length * (6*w+4*labelWidth n+7)+4 := by
  apply Nat.add_le_add_right
  exact Words.sum_le_length rows _ _ (fun p h => by have := len p h; omega)

#print axioms zip_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem seek_cap (hn : 0 < n) (k : ℕ) (pos : 0 < k) :
    let w := splitWidth n k
    let l := labelWidth n
    countCost n l+1+(l+1+(n+1+(n*(6*w+4*l+7)+4)))+1+
      (6*(n*(n*(2*w+l+2)+1))+2*n+1) ≤ passBudget n*k := by
  intro w l
  have b : l ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  let W := k*(2+2*(n+1))+(n+1)+2
  have h : w ≤ W := by unfold w splitWidth W; unfold l at b; omega
  unfold countCost
  apply le_trans (b := 8*n*(n+1)+9*n+6*(n+1)+9+1+
    (n+1+1+(n+1+(n*(6*W+4*(n+1)+7)+4)))+1+(6*(n*(n*(2*W+(n+1)+2)+1))+2*n+1))
  · gcongr
  unfold W passBudget
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one]
  ring_nf
  omega

#print axioms seek_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
