import CorrelationClustering.AstraVertexBits

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {n : ℕ}

def vertexRow {rs : List (Row (Fin n))} (x y : Ids rs) :=
  let t := @termsTest _ (binaryEq n) (n+1) x.1.terms y.1.terms
  (t.1 && sameInt (n+1) x.1.bound y.1.bound,(t.2+intFee (n+1))*vertexFee n)

theorem vertexRow_spec {rs : List (Row (Fin n))} {r : ℕ} (sm : Small n r rs) :
    KeyCost (vertexRow (rs := rs)) (rowFeeKey n r*vertexFee n) := by
  intro u v
  have h := rowKey_spec sm u v
  unfold vertexRow
  rw [Subsingleton.elim (binaryEq n) (inferInstance : DecidableEq (Fin n))]
  exact ⟨h.1,Nat.mul_le_mul_right _ h.2⟩

theorem readScale {κ α : Type*} (p q : κ → κ → Bool × ℕ) {b : ℕ} (pos : 1 ≤ b)
    (eq : ∀ i j, (q i j).1 = (p i j).1 ∧ (q i j).2 ≤ (p i j).2*b)
    (i : κ) (d : α) (t : List (κ × α)) :
    (paidRead q i d t).1 = (paidRead p i d t).1 ∧
    (paidRead q i d t).2 ≤ (paidRead p i d t).2*b := by
  induction t with
  | nil => simpa [paidRead] using pos
  | cons x xs ih =>
    obtain ⟨j,y⟩ := x
    simp only [paidRead,(eq j i).1]
    split
    · exact ⟨rfl,(eq j i).2⟩
    · rw [add_mul]
      exact ⟨ih.1,Nat.add_le_add (eq j i).2 ih.2⟩

theorem probeScale {xs : List (Fin n)} {r : ℕ} (t : GridWords (Vars xs r)) (i j : Vars xs r) :
    let a := paidProbe (keyTest xs r) t i j
    let z := paidProbe (vertexKey xs r) t i j
    z.1 = a.1 ∧ z.2 ≤ a.2 * vertexFee n := by
  have pos : 1 ≤ vertexFee n := by unfold vertexFee; omega
  have h (u v : Vars xs r) :
      (vertexKey xs r u v).1 = (keyTest xs r u v).1 ∧
      (vertexKey xs r u v).2 ≤ (keyTest xs r u v).2 * vertexFee n := by
    unfold vertexKey
    rw [Subsingleton.elim (binaryEq n) (inferInstance : DecidableEq (Fin n))]
    exact ⟨rfl,le_rfl⟩
  obtain ⟨eq,le⟩ := readScale _ _ pos h i [] t
  have a := readScale _ _ pos h j (0,1) (paidRead (keyTest xs r) i [] t).1
  simp only [paidProbe,eq,add_mul]
  exact ⟨a.1,Nat.add_le_add le a.2⟩

theorem keyStorage {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (r : ℕ) (u : Vars xs r) :
    colWidth n u.val.1.length ≤ (5*r+6)*vertexFee n := by
  have len := (columns_spec all r u.val).mp (List.mem_toFinset.mp u.property)
  exact (colWidth_le _ _).trans (Nat.mul_le_mul_right _ (by omega))

#print axioms vertexRow_spec
#print axioms probeScale
#print axioms keyStorage
end CorrelationClustering.Astra.Exec.Bits
