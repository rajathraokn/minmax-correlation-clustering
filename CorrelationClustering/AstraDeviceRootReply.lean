import CorrelationClustering.AstraBoxRootPlan
import CorrelationClustering.AstraDeviceDenseStart
import CorrelationClustering.AstraDeviceGatherGraph

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem root_cells (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) :
    (UnitBox.rootPlan n).map (slotValue x) = denseRows (slotQuery r x fee) := by
  let get := (meterMatrix (List.finRange n) (slotQuery r x fee)).1
  have h (y i : Fin n) : slotValue x (UnitBox.rootSlot n y.val i.val) = (get y i).1 := by
    change slotValue x (squareIndex n y.val i.val+2) = _
    rw [← offset_index r]
    exact slot_distance r x fee y i
  simp only [UnitBox.rootPlan,← List.map_coe_finRange,List.map_flatMap,List.flatMap_map,
    List.map_map,Function.comp_def,h,denseRows,matrixValues,List.product,get]

theorem root_reply (G : SignedGraph (Fin n)) (r : ℕ) (t out : Tape)
    (run : UnitBox.RootResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t out) :
    let vs := List.finRange n
    (out = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ x : Fin (boxCols vs r).length → ℚ,
      roundArray vs (UnitBox.pointTable vs r x) B r = cluster G r ∧
      ∀ fee : Col (Fin n) → ℕ, out = UnitBox.wirePair (UnitBox.pointWord B x)
        (UnitBox.wireRow (denseRows (slotQuery r x fee)) ++ false::t) := by
  intro vs
  obtain ⟨w,hw,rfl⟩ := run
  have size : (UnitBox.graphKeys vs G.pos G.neg r n).length - 1 = n := by
    simp [UnitBox.graphKeys]
  rw [size]
  rcases gather_graph G r t w hw with ⟨e,h⟩ | ⟨B,hB,x,e,h,_⟩
  · rw [e]
    exact Or.inl ⟨by simp [UnitBox.rootReturn,UnitBox.wire_split],h⟩
  · refine Or.inr ⟨B,hB,x,h,?_⟩
    intro fee
    rw [e,UnitBox.root_wire,← root_cells]
    rfl

#print axioms root_cells
#print axioms root_reply
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
