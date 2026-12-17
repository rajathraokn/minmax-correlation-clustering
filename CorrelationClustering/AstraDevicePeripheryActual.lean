import CorrelationClustering.AstraDevicePeripheryMask

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def peripheryTape (k K Z L M : ℕ) (bs : Tape) (xs : List ℚ) :=
  let us := localRemain k K Z bs xs
  let ts := peripheryMask us (256*(128*Z)) M xs
  (sweepRounds k L us xs k (ts,[false])).2

theorem periphery_grid (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    peripheryTape k K Z L M (packedMask S) (stretchRows (denseRows read)) = passRaw grid.2 := by
  intro get m u grid
  have eq : 128*Z = u := by simp [u,scaleWord_eq]
  rw [peripheryTape,gate_grid read S k K Z L M,periphery_mask,eq]
  exact sweep_grid read S m u L k M

theorem periphery_child (read : Query (Fin n)) (S : Finset (Fin n)) (B r L : ℕ) :
    let k := (startWord n r).1.1
    peripheryTape k L L (lightZ k L) B (packedMask S) (stretchRows (denseRows read)) =
      passRaw (siblingGrid read B r L L S).2 := by
  intro k
  have h : (thresholdWord B L 0).1 = B := by rw [thresholdWord_eq]; simp [threshold,Nat.sqrt_eq']
  have e := periphery_grid read S k L L (scaleWord k L).1.2.1 (thresholdWord B L 0).1
  dsimp only at e
  conv at e =>
    lhs
    rw [h,scaleWord_eq]
  exact e

def peripheryWords (k L B : ℕ) (xs : List ℚ) (masks : List Tape) :=
  masks.map fun bs => (bs,peripheryTape k L L (lightZ k L) B bs xs)

theorem periphery_words (read : Query (Fin n)) (ds : List (Finset (Fin n))) (B r L : ℕ) :
    peripheryWords (startWord n r).1.1 L B (stretchRows (denseRows read)) (ds.map packedMask) =
      siblingWords read B r L ds := by
  simp only [peripheryWords,List.map_map,Function.comp_def,periphery_child,siblingWords]

theorem periphery_actual (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ a ∈ runTasks G r, ∃ L B masks,
      sheetValid a (weaveFull a L (peripheryWords a.k L B (stretchRows a.qs) masks)) := by
  intro a ha
  obtain ⟨w,S,B,K,Z,rfl⟩ := weave_run G r a ha
  obtain ⟨ds,h⟩ := weave_node w S B r K Z
  let L := (scaleWord (startWord n r).1.1 Z).1.2.1
  refine ⟨L,B,ds.map packedMask,?_⟩
  rw [show (nodeTask w S B r K Z).k = (startWord n r).1.1 from rfl,
    show (nodeTask w S B r K Z).qs = denseRows w from rfl,periphery_words]
  exact h

#print axioms periphery_grid
#print axioms periphery_child
#print axioms periphery_words
#print axioms periphery_actual
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
