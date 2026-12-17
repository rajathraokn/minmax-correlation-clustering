import CorrelationClustering.AstraDeviceRadixCharge

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem packed_heavy (read : Query (Fin n)) (S : Finset (Fin n)) (B k m u L M : ℕ) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let nd := List.nodup_finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let f := fun P => retainExecute nd B k 1 P L L read
    let codes := (retainCache nd grid.1.2 grid.2 f).1
    let b := blank (grid.2.map viewPass)
    let H := (heavyScan xs grid.1.2 codes b).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    layerHeavy xs get S m u L k M (fun P => indexedExecute xs B k 1 P L L read) = (H,Q) := by
  intro xs get nd grid f codes b H Q
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  have cache := (retainCache_spec all nd get S m u L k M (f := f)
    (g := fun P => indexedExecute xs B k 1 P L L read)
    (fun P => (retainExecute_spec all nd B k 1 P L L read).1)).1
  unfold layerHeavy Q H
  rw [← sourceGrid_spec,(heavyScan_spec all _ _ _).1]
  unfold codes
  rw [cache]
  rfl

theorem heavy_charge (read : Query (Fin n)) (S : Finset (Fin n)) (B r countIn Z : ℕ) :
    let xs := List.finRange n
    let k := (startWord n r).1.1
    let get := (meterMatrix xs read).1
    let p := (scaleWord k Z).1
    let child := fun P => indexedExecute xs B k 1 P p.2.1 p.2.1 read
    let h := layerHeavy xs get S (count countIn Z).1 p.1 p.2.1 k (thresholdWord B Z 1).1 child
    let E := (indexedExecute xs B k 2 S countIn Z read).2
    (branchArg read h.2 h.1 B r Z).2 ≤ 26000000000000*E+9 := by
  intro xs k get p child h E
  let l := (enumerate xs h.2).toFinset.card
  let src := (Mix.prepare xs read (fun a b => (get a b).1) (layerTree xs get h.2) l).1
  have a : (5*n+16)*(passBudget n*k) ≤ 126*E :=
    (radix_pass read (count countIn Z).1 k Z).2.2.trans
      (Nat.mul_le_mul_left 126 (radix_charge read B k countIn Z 1 S))
  unfold branchArg
  split
  · rename_i large
    have tr := stage_tree (xs := xs) rfl B k 2 S countIn Z read
    rw [stageTree,if_pos large] at tr
    have hh : stageTree xs B k 1 h.1 l p.2.2 src ≤ 2*E := (Nat.le_add_left _ _).trans tr
    rw [stageTree] at hh
    have st : stageTime src p.2.2+1+(matrixTime (meterMatrix xs src).1 (scaleWord k p.2.2).1.1+1)
        ≤ 2*E := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hh)
    dsimp only
    rw [(tapeTree_spec (xs := List.finRange n) (fun _ => List.mem_finRange _) (meterMatrix (List.finRange n) read).1 h.2).1]
    change 56*(558*nodeCost src p.2.2 (scaleWord k p.2.2).1.1 (passBudget n*k) [])+9 ≤ _
    dsimp only [nodeCost,List.length_nil]
    unfold xs at st
    omega
  · exact Nat.zero_le _

#print axioms packed_heavy
#print axioms heavy_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
