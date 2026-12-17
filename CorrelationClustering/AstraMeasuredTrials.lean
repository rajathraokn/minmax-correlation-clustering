import CorrelationClustering.AstraPaidVerify

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

def measuredTrial (xs : List V) (pos neg : V → Finset V) (r B : ℕ) : Attempt V :=
  let rows := generate xs pos neg B r
  let out := packedIndex xs r rows.1
  let t := prepare out.1
  let z := t.1.paidVerify out.2.1 rows.1
  (if z.1 then some (B,t.1.rat) else none,out.2.2+(rows.2+t.2+z.2))

def extraTrial (n r : ℕ) := trialCap n r + (arithmeticCap n r + arithmeticCap n r)

theorem measuredTrial_spec (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V)
    (r B : ℕ) (hb : B ≤ xs.length) :
    let z := measuredTrial xs pos neg r B
    z.1 = (trial (denseRoutine xs r) pos neg B).1 ∧
    z.2 ≤ (packedIndex xs r (rows xs pos neg B r)).2.2 + extraTrial xs.length r := by
  let rs := rows xs pos neg B r
  let t := prepare (denseRoutine xs r rs)
  obtain ⟨rowsEq,gen⟩ := generate_spec xs pos neg B r
  have sm := rows_small all nd pos neg B r hb
  obtain ⟨p,lane,_⟩ := packedIndex_spec all sm
  change (packedIndex xs r rs).1 = denseRoutine xs r rs at p
  obtain ⟨ready,build⟩ := prepare_spec all (denseRoutine xs r rs)
  obtain ⟨eq,le⟩ := t.1.paidVerify_spec ready (prepare_raw _) rs
  obtain ⟨val,cost⟩ := t.1.binary_spec ready rs sm
  have size := entries_bound all nd pos neg B r hb
  have a : (t.1.binary (laneBits xs.length r) rs).2 ≤ arithmeticCap xs.length r :=
    cost.trans (Nat.mul_le_mul_right _ size)
  have pay : entries rs * (accessCap xs.length r + 2 + laneBits xs.length r) ≤
      checkCap xs.length r * (accessCap xs.length r+2) + arithmeticCap xs.length r := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ size)
      (Nat.mul_le_mul size (Nat.le_add_left _ _))
  have fee := le.trans (Nat.add_le_add a pay)
  have total : (generate xs pos neg B r).2 + t.2 + (t.1.paidVerify (laneBits xs.length r) rs).2 ≤
      extraTrial xs.length r := by
    change t.2 ≤ _ at build
    unfold extraTrial trialCap
    omega
  unfold t at eq val total
  unfold rs at eq val p total
  simp only [measuredTrial,trial,rowsEq,p,lane,eq,val]
  exact ⟨trivial,Nat.add_le_add_left total _⟩

def measuredTrials (xs : List V) (pos neg : V → Finset V) (r : ℕ) : ℕ → Attempt V
  | 0 => measuredTrial xs pos neg r 0
  | k+1 =>
    let prev := measuredTrials xs pos neg r k
    match prev.1 with
    | some _ => prev
    | none =>
      let z := measuredTrial xs pos neg r (k+1)
      (z.1,prev.2+z.2)

theorem measuredTrials_spec (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V)
    (r k : ℕ) (hk : k ≤ xs.length) :
    let z := measuredTrials xs pos neg r k
    z.1 = (trials (denseRoutine xs r) pos neg k).1 ∧
    z.2 ≤ (∑ B ∈ Finset.range (k+1), (packedIndex xs r (rows xs pos neg B r)).2.2) +
      (k+1)*extraTrial xs.length r := by
  induction k with
  | zero =>
    simp only [measuredTrials,trials,Finset.sum_range_one,zero_add,one_mul]
    exact measuredTrial_spec all nd pos neg r 0 hk
  | succ k ih =>
    obtain ⟨eq,le⟩ := ih (by omega)
    simp only [measuredTrials,trials,eq,Finset.sum_range_succ _ (k+1),Nat.succ_mul (k+1)]
    cases (trials (denseRoutine xs r) pos neg k).1 with
    | some z => exact ⟨eq,le.trans (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
    | none =>
      obtain ⟨same,cost⟩ := measuredTrial_spec all nd pos neg r _ hk
      refine ⟨same,?_⟩
      rw [add_add_add_comm]
      exact Nat.add_le_add le cost

#print axioms measuredTrial_spec
#print axioms measuredTrials_spec
end CorrelationClustering.Astra.Exec
