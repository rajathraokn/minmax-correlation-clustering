import CorrelationClustering.AstraDeviceMatrixPack

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem matrix_allowance {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (read : Query (Fin n)) (m k Z : ℕ) :
    let get := (meterMatrix xs read).1
    matrixTime get (scaleWord k Z).1.1 + 1 ≤ (measuredRoom xs get m k Z).1^6 := by
  intro get
  let d := (readMatrix xs read).1
  let H := room xs d m k Z
  have eq : (measuredRoom xs get m k Z).1 = H := (measuredRoom_spec all read m k Z).1
  rw [eq]
  have h := (room_bounds xs d m k Z).1
  have hZ : 32768*Z ≤ H := (room_bounds xs d m k Z).2.2.2.1
  have nle : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have big : 16*(n+1) ≤ H := by unfold H; omega
  have hd : 128*(scaleWord k Z).1.1 ≤ H := by rw [scaleWord_eq]; dsimp only; omega
  apply matrix_bill get _ _ big hd
  intro i j
  have width : widest d (xs.product xs) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have e : (fun i j => (get i j).1) = d := congrArg Prod.fst (meterMatrix_spec xs read).1
  have l := (widest_le _ _ _).mp width (i,j) (by simp [all])
  change digits (d i j) ≤ H at l
  rw [← e] at l
  exact l

#print axioms matrix_allowance
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Sum only the matrix comparison and handoff costs on the indexed recursion tree. -/
def probeTree (xs : List (Fin n)) (B k : ℕ) :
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
    (matrixTime get p.1+1) +
      ((layerSets xs get S m p.1 p.2.1 k M).map
        (fun P => probeTree xs B k r P p.2.1 p.2.1 w)).sum +
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        probeTree xs B k r h.1 l p.2.2 (Mix.prepare xs w d tree l).1
       else 0)

theorem probe_tree {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    probeTree xs B k s S K Z w ≤ 1 * (indexedExecute xs B k s S K Z w).2 := by
  induction s generalizing S K Z w with
  | zero => simp [probeTree]
  | succ r ih =>
    rw [probeTree,indexedExecute]
    apply layer_scale
    · intro g c
      unfold reserve
      have h := matrix_allowance all w (count K Z).1 k Z
      dsimp only at h
      omega
    · intro P
      exact ih P _ _ w
    · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      apply ih

#print axioms probe_tree
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
