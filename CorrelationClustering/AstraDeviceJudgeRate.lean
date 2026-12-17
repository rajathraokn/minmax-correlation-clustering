import CorrelationClustering.AstraDeviceJudgeBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem judge_term_fee {H : ℕ} (big : 16 ≤ H) (xs : List Ratio.Term)
    (len : xs.length ≤ H) (ok : ∀ x ∈ xs, Ratio.Small H x) :
    judgeFee (judgeTerms xs) ≤ 2*H^4+3 := by
  obtain ⟨_,l,r⟩ := Ratio.form_mass (by omega : 1 ≤ H) xs ok
  have b : (xs.length+1)^2*(2*H+8) ≤ H^4 := by
    calc
      _ ≤ (2*H)^2*(3*H) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
      _ = 12*H^3 := by ring
      _ ≤ H*H^3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have x := (Nat.size_le.mpr (Ratio.form xs).1.digits).trans (l.trans b)
  have y := (Nat.size_le.mpr (Ratio.form xs).2.1.digits).trans (r.trans b)
  have h := max_le x y
  simp only [judgeFee,judgeTerms]
  omega

theorem judge_total {H : ℕ} (big : 16 ≤ H) (qs : List JudgePair)
    (len : qs.length ≤ H) (ok : ∀ q ∈ qs, judgeFee q ≤ 2*H^4+3) :
    judgeWork qs+1 ≤ H^6 := by
  have bound (ls : List JudgePair) (h : ∀ q ∈ ls, judgeFee q ≤ 2*H^4+3) :
      (ls.map judgeFee).sum ≤ ls.length*(2*H^4+3) := by
    induction ls with
    | nil => simp
    | cons q ls ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))) (h _ List.mem_cons_self)
  have a := (bound qs ok).trans (Nat.mul_le_mul_right _ len)
  have b : H ≤ H^5 := Nat.le_self_pow (by decide) _
  have g : 16*H^5 ≤ H*H^5 := Nat.mul_le_mul_right _ big
  unfold judgeWork
  nlinarith

#print axioms judge_term_fee
#print axioms judge_total
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
