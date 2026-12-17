import CorrelationClustering.AstraDeviceDepthMatrixFeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sliceFactor (n k : ℕ) :=
  133651 * (800000000000000 * ((n+1)*((524288*(k+1))^6+1)))

theorem slice_factor (n k E : ℕ) (h : 0 < E) :
    133651*depthBound n k E 0 ≤ sliceFactor n k*E := by
  let A := (524288*(k+1))^6
  have le : A*E+0+1 ≤ (A+1)*E := by rw [Nat.add_mul,one_mul]; omega
  unfold sliceFactor depthBound
  rw [Nat.mul_assoc 133651,Nat.mul_assoc 800000000000000,Nat.mul_assoc (n+1)]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left n le) le

/-- Stop at remaining depth two. Budget each such call once with an empty caller suffix. -/
def treeSlice (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → ℕ
  | 0, _, _, _, _ => 0
  | r+1, S, K, Z, w =>
    if r = 1 then 133651*depthBound n k (indexedExecute xs B k 2 S K Z w).2 0 else
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z r).1
    let child := fun P => indexedExecute xs B k r P p.2.1 p.2.1 w
    let h := layerHeavy xs get S m p.1 p.2.1 k M child
    let tree := layerTree xs get h.2
    0 +
      ((layerSets xs get S m p.1 p.2.1 k M).map
        (fun P => treeSlice xs B k r P p.2.1 p.2.1 w)).sum +
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        treeSlice xs B k r h.1 l p.2.2 (Mix.prepare xs w d tree l).1
       else 0)

theorem tree_slice (xs : List (Fin n)) (B k s : ℕ)
    (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    treeSlice xs B k s S K Z w ≤ sliceFactor n k * (indexedExecute xs B k s S K Z w).2 := by
  induction s generalizing S K Z w with
  | zero => simp [treeSlice]
  | succ r ih =>
    rw [treeSlice]
    split
    · subst r
      apply slice_factor
      rw [indexedExecute]
      simp only [indexedLayer]
      omega
    · rw [indexedExecute]
      apply layer_scale
      · exact fun _ _ => Nat.zero_le _
      · exact fun P => ih P _ _ w
      · apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        apply ih

#print axioms slice_factor
#print axioms tree_slice
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
