import CorrelationClustering.AstraDeviceDepthRings

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def ringCuts (xs : List (Fin n)) (B k : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → List ℕ
  | 0, _, _, _, _ => []
  | r+1, S, K, Z, w =>
    if r = 1 then [133651*depthBound n k (indexedExecute xs B k 2 S K Z w).2 0] else
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z r).1
    let child := fun P => indexedExecute xs B k r P p.2.1 p.2.1 w
    let h := layerHeavy xs get S m p.1 p.2.1 k M child
    let tree := layerTree xs get h.2
    ((layerSets xs get S m p.1 p.2.1 k M).map
        (fun P => ringCuts xs B k r P p.2.1 p.2.1 w)).flatten ++
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        ringCuts xs B k r h.1 l p.2.2 (Mix.prepare xs w d tree l).1
       else [])

theorem cuts_sum (xs : List (Fin n)) (B k s : ℕ)
    (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    (ringCuts xs B k s S K Z w).sum = treeSlice xs B k s S K Z w := by
  induction s generalizing S K Z w with
  | zero => simp only [ringCuts,treeSlice,List.sum_nil]
  | succ r ih =>
    rw [ringCuts,treeSlice]
    split
    · exact List.sum_singleton
    · simp only [List.sum_append,List.sum_flatten,List.map_map,Function.comp_def,ih,zero_add]
      apply congrArg (_ + ·)
      split
      · exact ih _ _ _ _
      · exact List.sum_nil

theorem cut_floor (B k s : ℕ) (pos : 0 < k)
    (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    ∀ c ∈ ringCuts (List.finRange n) B k s S K Z w, passBudget n ≤ c := by
  induction s generalizing S K Z w with
  | zero => simp [ringCuts]
  | succ r ih =>
    rw [ringCuts]
    split
    · intro c hc
      rw [List.mem_singleton] at hc
      subst c
      let E := (indexedExecute (List.finRange n) B k 2 S K Z w).2
      have bill : passBudget n ≤ 126*E :=
        (Nat.le_mul_of_pos_right _ pos).trans
          ((Nat.le_mul_of_pos_left _ (show 0 < 5*n+16 by omega)).trans
            ((radix_pass w (count K Z).1 k Z).2.2.trans
              (Nat.mul_le_mul_left 126 (radix_charge w B k K Z 1 S))))
      have grow : E ≤ (524288*(k+1))^6*E := Nat.le_mul_of_pos_left E (by positivity)
      change passBudget n ≤ 133651*depthBound n k E 0
      dsimp only [depthBound]
      omega
    · intro c hc
      rcases List.mem_append.mp hc with left | right
      · obtain ⟨ys,hy,hc⟩ := List.mem_flatten.mp left
        obtain ⟨P,_,rfl⟩ := List.mem_map.mp hy
        exact ih P _ _ w _ hc
      · split at right
        · exact ih _ _ _ _ _ right
        · simp at right

#print axioms cuts_sum
#print axioms cut_floor
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
