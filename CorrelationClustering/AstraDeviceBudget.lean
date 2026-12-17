import CorrelationClustering.AstraDeviceCountClass

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Reserve two calls of countedClass per vertex for each covered pass.
The table and mask construction remain outside this reservation. -/
def passBudget (n : ℕ) := n * (2 * (63*(n+2)^3))

def layerBudget (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) :=
  passBudget n * (sourceGrid xs get S m u L k M).1.1.1.2.length

theorem layer_budget {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    layerBudget xs get S m u L k M = passBudget n * k := by
  have h := (maskLength all nd get S m u L k M).2
  rw [← sourceGrid_spec] at h
  simpa only [viewWork,List.length_map,layerBudget] using congrArg (passBudget n * ·) h

#print axioms layer_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Sum only the scan reservations on the indexed recursion tree. -/
def treeBudget (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → ℕ
  | 0, _, _, _, _ => 0
  | r+1, S, K, Z, w =>
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z r).1
    let child := fun P => indexedExecute xs B k r P p.2.1 p.2.1 w
    let h := layerHeavy xs get S m p.1 p.2.1 k M child
    let tree := layerTree xs get h.2
    layerBudget xs get S m p.1 p.2.1 k M +
      ((layerSets xs get S m p.1 p.2.1 k M).map
        (fun P => treeBudget xs B k r P p.2.1 p.2.1 w)).sum +
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        treeBudget xs B k r h.1 l p.2.2 (Mix.prepare xs w d tree l).1
       else 0)

theorem tree_budget {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    treeBudget xs B k s S K Z w ≤ passBudget n * (indexedExecute xs B k s S K Z w).2 := by
  induction s generalizing S K Z w with
  | zero => simp [treeBudget]
  | succ r ih =>
    rw [treeBudget,indexedExecute]
    apply layer_scale
    · intro g c
      rw [layer_budget all nd]
      apply Nat.mul_le_mul_left
      have : k ≤ k*(2*k) := by
        cases k with
        | zero => simp
        | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    · intro P
      exact ih P _ _ w
    · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      apply ih

#print axioms tree_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
