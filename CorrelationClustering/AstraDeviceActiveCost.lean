import CorrelationClustering.AstraDeviceActiveCall

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem feed_size (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (c : Fin n) :
    (feedArgs p U tab c).2.1.length ≤ 16*(n+2)^3 := by
  apply le_trans _ (child_space p U c tab len)
  change (fullInput p U c tab).2.2.1.length ≤ _
  unfold tapeSize
  omega

#print axioms feed_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem active_cost (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (i : Fin n → ℕ) (c : Fin n) :
    activeCost p U tab i c ≤ 5*i c + 126*(n+2)^3 := by
  have h := feed_size p U tab len c
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [activeCost,gatherCost,wordBits,field_length]
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms active_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pass_sum (a b : Fin n → ℕ) (x d : ℕ)
    (h : ∀ c, b c ≤ x+5*a c+d*(126*(n+2)^3)) :
    (∑ c, b c) ≤ n*x+5*(∑ c, a c)+d*passBudget n := by
  calc
    _ ≤ ∑ c, (x+5*a c+d*(126*(n+2)^3)) := Finset.sum_le_sum fun c _ => h c
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]
      simp only [passBudget,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      ring

#print axioms pass_sum
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem active_time (p : GridPass n) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (i : Fin n → ℕ) :
    activeTime p U tab i ≤ 5*(∑ c, i c)+passBudget n := by
  have all : (List.finRange n).toFinset = Finset.univ := by ext; simp
  unfold activeTime
  rw [← List.sum_toFinset _ (List.nodup_finRange n),all]
  simpa only [Nat.mul_zero,Nat.zero_add,one_mul] using
    pass_sum i (activeCost p U tab i) 0 1 (fun c => by
      simpa only [Nat.zero_add,one_mul] using active_cost p U tab len i c)

#print axioms active_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem active_cell_bound (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (tab : RetainTable n) (len : tab.length ≤ n)
    (i : Fin n → ℕ) (h : ∀ v, RecordTrace p U v tab (i v)) :
    ∃ j ≤ activeTime p U tab i + 5*i c + 2*(126*(n+2)^3), ActiveCellTrace p U c tab j := by
  obtain ⟨j,b,r⟩ := mark_run p U c tab (h c)
  have size := feed_size p U tab len c
  refine ⟨_,?_,active_call p U c tab i h r⟩
  have pos : 0 < (n+2)^3 := by positivity
  omega

#print axioms active_cell_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
