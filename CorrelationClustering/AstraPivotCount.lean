import CorrelationClustering.AstraPivot

namespace CorrelationClustering.Astra.LP.Elim
open Matrix
variable {κ : Type*} [DecidableEq κ]

/-- Count every filled matrix cell and allow a full pivot scan plus one
attempt at each visited column, even on an early singular exit. -/
def counted (xs : List κ) : List κ → Mat κ → ℚ × ℕ
  | [], _ => (1,0)
  | i::is, A =>
    match xs.find? (fun j => decide (A j i ≠ 0)) with
    | none => (0,xs.length+1)
    | some j =>
      let B := exchange A i j
      let t := table xs (sweep B i)
      let z := counted xs is t.1
      (parity i j * (B i i * z.1),z.2+(t.2+xs.length+1))

def stage (p : ℕ) := p^2+p+1

theorem counted_spec (xs is : List κ) (A : Mat κ) :
    (counted xs is A).1 = run xs is A ∧
    (counted xs is A).2 ≤ is.length * stage xs.length := by
  induction is generalizing A with
  | nil => simp [counted,run]
  | cons i is ih =>
    rw [counted,run,List.length_cons,Nat.succ_mul]
    cases h : xs.find? (fun j => decide (A j i ≠ 0)) with
    | none => exact ⟨rfl,by dsimp only; unfold stage; omega⟩
    | some j =>
      obtain ⟨eq,le⟩ := ih (table xs (sweep (exchange A i j) i)).1
      simp only [eq,table_size]
      exact ⟨trivial,Nat.add_le_add_right le _⟩

def measure (xs : List κ) (A : Mat κ) :=
  let t := table xs A
  let z := counted xs xs t.1
  (z.1,z.2 + t.2)

def perDet (p : ℕ) := p * stage p + p^2

theorem measure_spec (xs : List κ) (A : Mat κ) :
    (measure xs A).1 = determinant xs A ∧ (measure xs A).2 ≤ perDet xs.length := by
  obtain ⟨eq,le⟩ := counted_spec xs xs (table xs A).1
  simp only [measure,determinant,perDet,table_size,eq]
  exact ⟨trivial,Nat.add_le_add_right le _⟩

/-- One determinant and one numerator determinant per key. -/
def batch (xs : List κ) (A : Mat κ) (a : κ → ℚ) :=
  (measure xs A).2 + (xs.map fun j => (measure xs (A.updateCol j a)).2).sum

def perBatch (p : ℕ) := (p+1) * perDet p

theorem batch_le (xs : List κ) (A : Mat κ) (a : κ → ℚ) :
    batch xs A a ≤ perBatch xs.length := by
  have aux (ys : List κ) :
      (ys.map fun j => (measure xs (A.updateCol j a)).2).sum ≤ ys.length * perDet xs.length := by
    induction ys with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (measure_spec _ _).2
  rw [batch,perBatch,Nat.succ_mul,add_comm]
  exact Nat.add_le_add (aux xs) (measure_spec _ _).2

#print axioms measure_spec
#print axioms batch_le
end CorrelationClustering.Astra.LP.Elim

namespace CorrelationClustering.Astra.LP.Elim
open Matrix
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ]

/-- Instrument only the elimination work. The charge follows precisely
the cuts taken, without a feasibility hypothesis. -/
def cutCost (xs : List κ) (sep : Cut.Vec κ → Option (Cut.Vec κ)) :
    ℕ → Cut.State κ → ℕ
  | 0, _ => 0
  | k+1, S =>
    match sep S.c with
    | none => 0
    | some a => if a = 0 then 0 else
        batch xs S.P a + cutCost xs sep k (advance xs S a)

theorem cutCost_le (xs : List κ) (sep : Cut.Vec κ → Option (Cut.Vec κ))
    (k : ℕ) (S : Cut.State κ) :
    cutCost xs sep k S ≤ k * perBatch xs.length := by
  induction k generalizing S with
  | zero => simp [cutCost]
  | succ k ih =>
    rw [cutCost,Nat.succ_mul,add_comm]
    split
    · exact Nat.zero_le _
    next a h =>
      split
      · exact Nat.zero_le _
      exact Nat.add_le_add (batch_le _ _ _) (ih _)

variable [DecidableEq ι] [Fintype ι]

def growCost (xs : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :
    List ι → Finset ι → ℕ
  | [], _ => 0
  | i::js, s =>
    let u := insert i s
    let ids := [false,true].product is
    let m := Fintype.card (Bool × ι)
    let p := Fintype.card κ
    let sep := Cut.separate (-(Face.paired A u)) (-(Face.target b u)) (weakPrecision m p M) ids
    let yes := Face.query A b M (weak xs ids) u
    cutCost xs sep (Cut.fuel p (Cut.radiusDen m p M)) (Cut.start κ) +
      growCost xs A b M is js (if yes then u else s)

theorem growCost_le (xs : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (is js : List ι) (s : Finset ι) :
    let m := Fintype.card (Bool × ι)
    let p := Fintype.card κ
    growCost xs A b M is js s ≤
      js.length * Cut.fuel p (Cut.radiusDen m p M) * perBatch xs.length := by
  dsimp only
  induction js generalizing s with
  | nil => simp [growCost]
  | cons i js ih =>
    rw [growCost,List.length_cons,Nat.succ_mul,add_mul,add_comm _ (_ * perBatch _)]
    exact Nat.add_le_add (cutCost_le _ _ _ _) (ih _)

def solveCost (xs : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :=
  let ask := Face.query A b M (weak xs ([false,true].product is))
  let s := Face.grow ask is ∅
  let T := Face.mask A s
  let c := Face.rhs b s
  growCost xs A b M is is ∅ + batch xs ((Tᵀ * T).map (Int.castRingHom ℚ))
    (fun j => ((Tᵀ *ᵥ c) j : ℚ))

theorem solveCost_le (xs : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :
    let m := Fintype.card (Bool × ι)
    let p := Fintype.card κ
    solveCost xs A b M is ≤
      (is.length * Cut.fuel p (Cut.radiusDen m p M) + 1) * perBatch xs.length := by
  dsimp only [solveCost]
  rw [Nat.succ_mul]
  exact Nat.add_le_add (growCost_le _ _ _ _ _ _ _) (batch_le _ _ _)

#print axioms solveCost_le
end CorrelationClustering.Astra.LP.Elim

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V]

def pivotCost (xs : List V) (r : ℕ) (rs : List (Row V)) :=
  Elim.solveCost (keys xs r) (dense xs r rs) (right rs) (height xs.length) (indices rs)

theorem pivotCost_le (xs : List V) (r : ℕ) (rs : List (Row V)) :
    pivotCost xs r rs ≤ (Cut.allowance xs r rs + 1) * Elim.perBatch (keys xs r).length :=
  Elim.solveCost_le _ _ _ _ _

theorem batch_power (xs : List V) (r : ℕ) :
    Elim.perBatch (keys xs r).length ≤ (xs.length+524288)^(12*r+20) := by
  let B := xs.length+524288
  have two : 2 ≤ B := by unfold B; omega
  have base : xs.length ≤ B^1 := Rate.small (by unfold B; omega)
  have one : 1 ≤ B^0 := by simp
  have cols : (keys xs r).length ≤ B^(3*r+4) := by
    simp only [keys,List.length_map,List.length_attach]
    have h := Rate.times (Rate.raise (Rate.plus two (Rate.raise base 2) one) r)
      (Rate.raise base 4)
    exact (columns_bound xs r).trans h
  have bound : (keys xs r).length+1 ≤ B^(3*r+5) := by
    exact (Rate.plus two cols one).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have le (p : ℕ) : Elim.perBatch p ≤ (p+1)^4 := by
    rw [show Elim.perBatch p = p*(p+1)^3 by unfold Elim.perBatch Elim.perDet Elim.stage; ring,
        pow_succ' _ 3]
    exact Nat.mul_le_mul_right _ (Nat.le_succ p)
  exact (le _).trans ((Rate.raise bound 4).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Total elimination charge even if every budget is attempted. This counts
matrix fills and allows a full search at each pivot. It excludes bit costs. -/
theorem pivot_all (xs : List V) (pos neg : V → Finset V) (r : ℕ) :
    ∑ b ∈ Finset.range (xs.length+1), pivotCost xs r (rows xs pos neg b r) ≤
      (xs.length+524288)^(40*r+157) := by
  let B := xs.length+524288
  have two : 2 ≤ B := by unfold B; omega
  have extra : xs.length+1 ≤ B^1 := Rate.small (by unfold B; omega)
  refine le_trans (Finset.sum_le_sum (fun b _ => pivotCost_le xs r (rows xs pos neg b r))) ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    smul_eq_mul,mul_one]
  have h := Rate.times (Rate.plus two (Cut.all_budgets xs pos neg r) extra) (batch_power xs r)
  exact h.trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms pivot_all
end CorrelationClustering.Astra.Exec
