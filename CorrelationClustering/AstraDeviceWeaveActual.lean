import CorrelationClustering.AstraDeviceWeaveTail

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem weave_suffix (read : Query (Fin n)) (S : Finset (Fin n)) (B r Z L : ℕ)
    (ds : List (Finset (Fin n))) (a : NodeTask)
    (hk : a.k = (startWord n r).1.1) (hz : a.Z = Z) (hl : L = (scaleWord a.k a.Z).1.2.1)
    (hs : a.bs = packedMask S) (hq : a.qs = denseRows read)
    (ht : a.t = suffixRest read B r Z L ds) :
    sheetValid a (weaveFull a L (siblingWords read B r L ds)) := by
  rw [weave_tail read B r L ds a hk hq]
  refine ⟨?_,?_,?_⟩
  · have eq : a.k = rounds a.bs.length := by simp [hs,hk,packedMask,(startWord_spec n r).1]
    exact hl.le.trans (sheet_scale a eq)
  · intro bs h
    obtain ⟨P,_,rfl⟩ := List.mem_map.mp h
    simp [hs,packedMask]
  · have eq : (ds.map packedMask).map (sheetRow a L) = ds.map (childTableAt read B r L) := by
      simp only [List.map_map,sheetRow,hk,hq,Function.comp_def]
      exact List.map_congr_left (fun x _ => choice_child read x B r L)
    dsimp only [sheetData]
    rw [eq,hz,ht,suffixRest,← reply_pair (matrixInput read),UnitBox.wire_split]
    rfl

set_option maxHeartbeats 1500000 in
theorem weave_node (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask w S B r K Z
    let L := (scaleWord a.k a.Z).1.2.1
    ∃ ds, sheetValid a (weaveFull a L (siblingWords w B r L ds)) := by
  intro a L
  exact ⟨_,weave_suffix w S B r Z L _ a rfl rfl rfl rfl rfl rfl⟩

theorem weave_actual (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ a ∈ runTasks G r, ∃ L ps, sheetValid a (weaveFull a L ps) := by
  intro a ha
  obtain ⟨w,S,B,K,Z,rfl⟩ := weave_run G r a ha
  obtain ⟨ds,h⟩ := weave_node w S B r K Z
  exact ⟨_,_,h⟩

#print axioms weave_suffix
#print axioms weave_node
#print axioms weave_actual
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
