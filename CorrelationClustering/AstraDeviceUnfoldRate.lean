import CorrelationClustering.AstraDeviceUnfoldBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def packedScores : List UnitBox.ScoreRow → List Bool
  | [] => []
  | s::ss => true::UnitBox.wirePair (UnitBox.scorePack s) (packedScores ss)

theorem unfold_wire (ss : List UnitBox.ScoreRow) (z : Tape) :
    unfoldFeed ss z = packedScores ss ++ false::z := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [unfoldFeed,packedScores,reply_pair,ih,List.cons_append]
    simp only [tagged_protect,List.append_assoc,List.cons_append]

def jobBudget (qs : List UnitBox.ScoreRow) :=
  4*((qs.map (fun q => (UnitBox.scorePack q).length)).sum+qs.length)+5

theorem unfold_fee (qs : List UnitBox.ScoreRow) :
    unfoldFee (UnitBox.scoreFold qs) ≤ 16*jobBudget qs := by
  have h := UnitBox.score_prefix qs qs.length
  rw [List.take_length,UnitBox.score_size] at h
  unfold unfoldFee jobBudget
  omega

def jobsBudget (jobs : List (List UnitBox.ScoreRow)) :=
  1+2*(jobs.map jobBudget).sum+2*jobs.length

theorem unfold_rate (jobs : List (List UnitBox.ScoreRow)) :
    unfoldWork jobs+1 ≤ 8*jobsBudget jobs := by
  unfold unfoldWork jobsBudget
  induction jobs with
  | nil => decide
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have h := unfold_fee q
    omega

theorem unfold_small {H : ℕ} (big : 16 ≤ H) (q : Ratio.Term) (h : Ratio.Small H q) :
    (UnitBox.scorePack (scoreFields q)).length ≤ 5*H+2 := by
  have le (x : ℕ) (hx : x ≤ H) : x.size ≤ H :=
    Nat.size_le.mpr (hx.trans_lt (Nat.lt_two_pow_self))
  unfold Ratio.Small at h
  rw [UnitBox.score_size]
  simp only [scoreFields,Ratio.num,Ratio.den]
  split <;> apply Nat.add_le_add_right <;>
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (le _ (by omega)))
      (Nat.mul_le_mul_left 2 (le _ (by omega)))) (le _ (by omega))) (by omega)

theorem unfold_sum {α : Type} (f : α → ℕ) (b : ℕ) (xs : List α)
    (ok : ∀ q ∈ xs, f q ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun u hu => ok _ (List.mem_cons_of_mem _ hu))) (ok _ List.mem_cons_self)

theorem unfold_term {H : ℕ} (big : 16 ≤ H) (xs : List Ratio.Term)
    (len : xs.length ≤ H) (ok : ∀ q ∈ xs, Ratio.Small H q) :
    jobBudget (xs.reverse.map scoreFields) ≤ H^4 := by
  have h := unfold_sum (fun q => (UnitBox.scorePack (scoreFields q)).length) (5*H+2) xs.reverse
    (fun q hq => unfold_small big q (ok _ (List.mem_reverse.mp hq)))
  rw [List.length_reverse] at h
  have a := h.trans (Nat.mul_le_mul_right _ len)
  have b : 16*H ≤ H*H := Nat.mul_le_mul_right _ big
  have c : 16*H^2 ≤ H*H^2 := Nat.mul_le_mul_right _ big
  have d : 16*H^3 ≤ H*H^3 := Nat.mul_le_mul_right _ big
  simp only [jobBudget,List.map_map,Function.comp_def,List.length_map,List.length_reverse]
  nlinarith

theorem unfold_charge (read : Query (Fin n)) (S : Finset (Fin n)) (m u k Z : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let js := scoreJobs get S m u k
    jobsBudget js ≤ radixSize read m k Z ^ 6 ∧ unfoldWork js+1 ≤ 8*radixSize read m k Z ^ 6 := by
  intro get js
  let H := radixSize read m k Z
  have hn : 16*((List.finRange n).length+1) ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  rw [List.length_finRange] at hn
  have hm : 16*(m+1) ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hz : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hk : 524288*(k+1) ≤ H := (Nat.le_mul_of_pos_right _ (Nat.succ_pos Z)).trans hz
  have big : 16 ≤ H := by omega
  have len : js.length ≤ H := by
    simp only [js,scoreJobs,ticks,List.length_map,List.length_range]
    omega
  have ok : ∀ q ∈ js, jobBudget q ≤ H^4 := by
    intro q hq
    unfold js scoreJobs at hq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨lt,hs⟩ := judge_small (H := H) get (enumerate (List.finRange n) S).toFinset
      u k m j (by omega) (by omega) (by omega)
    exact unfold_term big _ lt hs
  have a := (unfold_sum jobBudget _ js ok).trans (Nat.mul_le_mul_right _ len)
  have b : H ≤ H^5 := Nat.le_self_pow (by decide) _
  have g : 16*H^5 ≤ H*H^5 := Nat.mul_le_mul_right _ big
  have h : jobsBudget js ≤ H^6 := by unfold jobsBudget; nlinarith
  exact ⟨h,(unfold_rate js).trans (Nat.mul_le_mul_left _ h)⟩

#print axioms unfold_wire
#print axioms unfold_fee
#print axioms unfold_rate
#print axioms unfold_small
#print axioms unfold_sum
#print axioms unfold_term
#print axioms unfold_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
