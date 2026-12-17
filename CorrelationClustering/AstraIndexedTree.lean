import CorrelationClustering.AstraMatrixRead
import CorrelationClustering.AstraTreeTrace

namespace CorrelationClustering.Astra.Exec.Bits.Radial

variable {n : ℕ}

def edgeProbe (get : Fin n → Fin n → ℚ × ℕ) (a b : Fin n × Fin n) :=
  let x := get a.1 a.2
  let y := get b.1 b.2
  let z := leRat x.1 y.1
  (z.1.1,z.2+x.2+y.2)

theorem edgeProbe_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (m k Z : ℕ) (a b : Fin n × Fin n) :
    let d := (readMatrix xs read).1
    let z := edgeProbe (meterMatrix xs read).1 a b
    z.1 = (leRat (d a.1 a.2) (d b.1 b.2)).1.1 ∧ z.2 ≤ (room xs d m k Z)^4 := by
  obtain ⟨eq,h⟩ := meterMatrix_spec xs read
  rw [← eq]
  refine ⟨rfl,?_⟩
  let get := (meterMatrix xs read).1
  let d := fun i j => (get i j).1
  let H := room xs d m k Z
  have large : 16*(xs.length+1) ≤ H := (room_bounds xs d m k Z).1
  have size : widest d (xs.product xs) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have f (p : Fin n × Fin n) := (widest_le _ _ _).mp size p (by cases p; simp [all])
  have le : span (d a.1 a.2) (d b.1 b.2).num (d b.1 b.2).den ≤ H := max_le (f a) (f b)
  have cmp : (leRat (d a.1 a.2) (d b.1 b.2)).2 ≤ cmpFee H := by
    apply (cross_spec _ _ _ (d b.1 b.2).den_pos).2.trans
    unfold cmpFee mulFee
    gcongr
  have probe (p : Fin n × Fin n) : (get p.1 p.2).2 ≤ H^3 := by
    have u : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
    have s : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    apply (h p.1 p.2).trans
    rw [pow_succ H 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by unfold vertexFee; omega)
  apply (Nat.add_le_add (Nat.add_le_add cmp (probe a)) (probe b)).trans
  change _ ≤ H^4
  have big : 16 ≤ H := by omega
  have u := Nat.mul_le_mul_right (H^2) big
  have v := Nat.mul_le_mul_right (H^3) big
  unfold cmpFee mulFee
  nlinarith

def indexedTree (xs : List (Fin n)) (read : Query (Fin n)) (qs : List (Fin n)) :=
  let tab := meterMatrix xs read
  let ps := qs.product qs
  let sorted := meterSort (edgeProbe tab.1) ps.length ps
  let out := sweep xs sorted.1.1 ∅ id
  ((out.1,sorted.1.2 + out.2),tab.2,sorted.2)

theorem indexedTree_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (m k Z : ℕ) (qs : List (Fin n)) :
    let a := indexedTree xs read qs
    let d := (readMatrix xs read).1
    a.1 = binaryTree xs d qs ∧ a.2.1 = (readMatrix xs read).2 ∧
    a.2.2 ≤ a.1.2 * (room xs d m k Z)^4 := by
  have spec := edgeProbe_spec all read m k Z
  have eq (a b) := (spec a b).1
  obtain ⟨e,b⟩ := meterSort_spec (edgeProbe (meterMatrix xs read).1)
    ((room xs (readMatrix xs read).1 m k Z)^4)
    (fun a b => (spec a b).2) (qs.product qs).length (qs.product qs)
  refine ⟨?_,rfl,b.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  simp only [indexedTree,e,eq,binaryTree]

#print axioms edgeProbe_spec
#print axioms indexedTree_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
