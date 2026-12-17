import CorrelationClustering.AstraDeviceCullCap

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem cull_keys (ps : List (Finset (Fin n))) :
    (ps.map packedMask).dedup = (packedDistinct ps).1.map packedMask := by
  have inj : Function.Injective (packedMask (n := n)) := fun _ _ h => (packedMask_eq _ _).mp h
  have e := (packedKeys_spec (Nat.le_max_left n ps.length) ps (Nat.le_max_right _ _)).1
  rw [List.dedup_map_of_injective inj,packedDistinct,e,(distinct_spec ps).1]

def cullMasks (k K Z L M : ℕ) (bs : Tape) (xs : List ℚ) :=
  let us := localRemain k K Z bs xs
  let ts := peripheryMask us (256*(128*Z)) M xs
  (harvestRounds k L us xs k (ts,[])).2.dedup

theorem cull_grid (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    let ds := (packedDistinct (sourceJobs vs grid.1.2 grid.2).1).1
    cullMasks k K Z L (min M n) (packedMask S) (stretchRows (denseRows read)) = ds.map packedMask := by
  intro vs get m u grid ds
  have h : 128*Z = u := by simp [u,scaleWord_eq]
  have len : (packedMask grid.1.2).length = n := by simp [packedMask]
  rw [cullMasks,gate_grid read S k K Z L M]
  have e := sprout_clip (packedMask grid.1.2) (256*(128*Z)) M (stretchRows (denseRows read))
  rw [len] at e
  rw [e,periphery_mask,h,harvest_grid read S m u L k M,cull_keys]

def cullData (a : NodeTask) (L B M : ℕ) (jobs : Tape) : SproutInput :=
  ⟨L,B,M,cullMasks a.k a.K a.Z L M a.bs (stretchRows a.qs),jobs⟩

theorem cull_actual (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ a ∈ runTasks G r, ∃ L B M jobs, sproutValid a (cullData a L B M jobs) ∧
      ∃ (w : Query (Fin n)) (S : Finset (Fin n)) (ds : List (Finset (Fin n))),
        a.qs = denseRows w ∧ a.bs = packedMask S ∧
        (cullData a L B M jobs).masks = ds.map packedMask := by
  intro a ha
  obtain ⟨w,S,B,K,Z,rfl⟩ := weave_run G r a ha
  obtain ⟨jobs,ev⟩ := sprout_parent w S B r K Z
  let a := nodeTask w S B r K Z
  let k := (startWord n r).1.1
  let L := (scaleWord k Z).1.2.1
  let M := (thresholdWord B Z 1).1
  let vs := List.finRange n
  let get := (meterMatrix vs w).1
  let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 L k M).1.1.1
  let ds := (packedDistinct (sourceJobs vs grid.1.2 grid.2).1).1
  let i := cullData a L (min B n) (min M n) jobs
  have em : i.masks = ds.map packedMask := cull_grid w S k K Z L M
  refine ⟨L,min B n,min M n,jobs,?_,w,S,ds,rfl,rfl,em⟩
  have len : a.bs.length = n := by
    change (packedMask S).length = n
    simp [packedMask]
  change sproutValid a i
  refine ⟨?_,?_,?_,ev,?_⟩
  · rw [len]
    exact congrArg Prod.fst (startWord_spec n r).1
  · rw [len]
    exact min_le_right _ _
  · rw [len]
    exact min_le_right _ _
  · have eq : sproutList a i = siblingWords w B r L ds := by
      rw [sproutList,em]
      exact sprout_words w ds B r L
    rw [eq]
    exact weave_suffix w S B r Z L ds a rfl rfl rfl rfl rfl rfl

#print axioms cull_keys
#print axioms cull_grid
#print axioms cull_actual
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
