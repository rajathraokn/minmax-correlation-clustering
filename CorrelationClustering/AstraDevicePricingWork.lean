import Mathlib.Algebra.Polynomial.Eval.Degree
import CorrelationClustering.AstraDeviceForestMachine

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pricing_scale (P : Polynomial ℕ) {x C W : ℕ} (h : x ≤ C*W^2) (pos : 1 ≤ W) :
    P.eval x ≤ P.eval C * W^(2*P.natDegree) := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have le : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have w := Nat.pow_le_pow_right (show 0 < W from pos) (Nat.mul_le_mul_left 2 le)
  apply (Nat.mul_le_mul_left (P.coeff i) (Nat.pow_le_pow_left h i)).trans
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_left _ w

def priceFactor (P : Polynomial ℕ) :=
  93217639 + P.eval (87734246*sliceConstant)

theorem pricing_node (P : Polynomial ℕ) (a : NodeTask) (pos : 0 < a.D) {W : ℕ}
    (hw : 1 ≤ W) (h : nodeCut a ≤ sliceConstant*W^2) :
    nodePrice P a ≤ nodeCut a*(priceFactor P * W^(2*P.natDegree)) := by
  have cut : a.D ≤ nodeCut a := by unfold nodeCut; omega
  have le := pricing_scale P (C := 87734246*sliceConstant) (W := W)
    (x := 87734246*a.D) (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (cut.trans h)) hw
  have one : 1 ≤ W^(2*P.natDegree) := Nat.pow_pos hw
  unfold nodePrice priceFactor
  rw [add_mul,mul_add]
  apply Nat.add_le_add
  · rw [← mul_assoc,mul_comm (nodeCut a)]
    exact (Nat.mul_le_mul_left _ cut).trans (Nat.le_mul_of_pos_right _ one)
  · exact le.trans (Nat.le_mul_of_pos_left _ (pos.trans_le cut))

theorem pricing_sum (P : Polynomial ℕ) (xs : List NodeTask) (W : ℕ) (hw : 1 ≤ W)
    (pos : ∀ a ∈ xs, 0 < a.D) (h : (xs.map nodeCut).sum ≤ sliceConstant*W^2) :
    (xs.map (nodePrice P)).sum ≤ (xs.map nodeCut).sum*(priceFactor P * W^(2*P.natDegree)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons] at h
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (pricing_node P a (pos _ List.mem_cons_self) hw (by omega))
      (ih (fun b hb => pos b (List.mem_cons_of_mem _ hb)) (by omega))

def taskCost (P : Polynomial ℕ) (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((runTasks G r).map (nodePrice P)).sum

def priceDegree (P : Polynomial ℕ) := 2+2*P.natDegree

def priceConstant (P : Polynomial ℕ) := sliceConstant*priceFactor P

set_option synthInstance.maxSize 24576 in
theorem pricing_work (P : Polynomial ℕ) (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n)
    (hr : 4 ≤ r) :
    taskCost P G r ≤ priceConstant P * (binaryWork G r)^priceDegree P := by
  have g := forest_run G r
  have h := g.1.le.trans (run_slice G hn hr)
  have hw : 1 ≤ binaryWork G r := by
    change 0 < binaryWork G r
    unfold binaryWork seedFee
    positivity
  apply (pricing_sum P (runTasks G r) _ hw (fun a ha => (g.2 a ha).2) h).trans
  apply (Nat.mul_le_mul_right _ h).trans
  unfold priceConstant priceDegree
  rw [pow_add]
  exact le_of_eq (by ring)

#print axioms pricing_scale
#print axioms pricing_node
#print axioms pricing_sum
#print axioms pricing_work
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
