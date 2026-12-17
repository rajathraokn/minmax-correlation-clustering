import CorrelationClustering.AstraDeviceNodeTM
import CorrelationClustering.AstraDeviceRingBill

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def taskTree (B r : ℕ) :
    ℕ → Finset (Fin n) → ℕ → ℕ → Query (Fin n) → List NodeTask
  | 0, _, _, _, _ => []
  | s+1, S, K, Z, w =>
    if s = 1 then [nodeTask w S B r K Z] else
    let xs := List.finRange n
    let k := (startWord n r).1.1
    let p := (scaleWord k Z).1
    let m := (count K Z).1
    let get := (meterMatrix xs w).1
    let d := fun i j => (get i j).1
    let M := (thresholdWord B Z s).1
    let child := fun P => indexedExecute xs B k s P p.2.1 p.2.1 w
    let h := layerHeavy xs get S m p.1 p.2.1 k M child
    let tree := layerTree xs get h.2
    ((layerSets xs get S m p.1 p.2.1 k M).map
        (fun P => taskTree B r s P p.2.1 p.2.1 w)).flatten ++
      (if 1 < h.2.card then
        let l := (enumerate xs h.2).toFinset.card
        taskTree B r s h.1 l p.2.2 (Mix.prepare xs w d tree l).1
       else [])

def nodeCut (a : NodeTask) := 133651*a.D

set_option maxHeartbeats 1500000 in
theorem forest_cut (B r s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n))
    (hk : K ≤ n+Z) :
    (taskTree B r s S K Z w).map nodeCut =
      ringCuts (List.finRange n) B (startWord n r).1.1 s S K Z w := by
  induction s generalizing S K Z w with
  | zero => rfl
  | succ s ih =>
    rw [taskTree,ringCuts]
    split
    · simp only [List.map_cons,List.map_nil,nodeCut,node_task w S B r K Z hk]
    · rw [List.map_append,List.map_flatten,List.map_map]
      apply congrArg₂ List.append
      · apply congrArg List.flatten
        apply List.map_congr_left
        intro P _
        exact ih P _ _ w (Nat.le_add_left _ _)
      · split
        · exact ih _ _ _ _ ((Finset.card_le_univ _).trans (by simp))
        · rfl

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem forest_valid (hn : 0 < n) (B r s : ℕ) (S : Finset (Fin n))
    (K Z : ℕ) (w : Query (Fin n)) (hk : K ≤ n+Z) :
    ∀ a ∈ taskTree B r s S K Z w, nodeValid depthBundle (.inl (.inl .first)) a ∧ 0 < a.D := by
  induction s generalizing S K Z w with
  | zero => simp [taskTree]
  | succ s ih =>
    rw [taskTree]
    intro a ha
    split at ha
    · rw [List.mem_singleton] at ha
      subst a
      refine ⟨node_valid hn w S B r K Z hk,?_⟩
      dsimp only [nodeTask,depthBound]
      omega
    · rcases List.mem_append.mp ha with h | h
      · obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp h
        obtain ⟨P,_,rfl⟩ := List.mem_map.mp hy
        exact ih P _ _ w (Nat.le_add_left _ _) a mem
      · split at h
        · exact ih _ _ _ _ ((Finset.card_le_univ _).trans (by simp)) a h
        · simp at h

#print axioms forest_cut
#print axioms forest_valid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
