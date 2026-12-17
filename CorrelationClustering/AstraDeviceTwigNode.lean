import CorrelationClustering.AstraDeviceTwigGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem twig_children (read : Query (Fin n)) (S : Finset (Fin n)) (B k K Z L M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 L k M).1.1.1
    let ds := (packedDistinct (sourceJobs vs grid.1.2 grid.2).1).1
    let rows := twigRows ds (fun P => (Mix.execute vs B k 1 P L L read).1)
    rows.map Prod.fst = cullMasks k K Z L (min M n) (packedMask S) (stretchRows (denseRows read)) ∧
    rows.length ≤ n ∧ ∀ t ∈ rows, t.1.length = n ∧ t.2.length = n ∧ ∀ x ∈ t.2, x < n := by
  intro vs get grid ds rows
  rw [cull_grid read S k K Z L M]
  refine ⟨by simp [rows,twigRows,ds,grid,get,vs,Function.comp_def],?_,?_⟩
  · have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
    obtain ⟨eq,_,jl,_⟩ := retainJobs_spec all (List.nodup_finRange n)
      get S (count K Z).1 (scaleWord k Z).1.1 L k M
    have size : (sourceJobs vs grid.1.2 grid.2).1.length ≤ vs.length :=
      (congrArg List.length eq).le.trans jl
    rw [show rows.length = ds.length by simp [rows,twigRows]]
    unfold ds
    rw [(packedDistinct_spec all _ size).1,(distinct_spec _).1]
    exact (List.dedup_sublist _).length_le.trans (size.trans List.length_finRange.le)
  · intro t ht
    obtain ⟨P,_,rfl⟩ := List.mem_map.mp ht
    refine ⟨by simp [packedMask],by simp,?_⟩
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact Fin.isLt _

theorem twig_node (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    let k := (startWord n r).1.1
    let L := (scaleWord k Z).1.2.1
    let M := (thresholdWord B Z 1).1
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let grid := (sourceGrid vs get S (count K Z).1 (scaleWord k Z).1.1 L k M).1.1.1
    let ds := (packedDistinct (sourceJobs vs grid.1.2 grid.2).1).1
    let rows := twigRows ds (fun P => (Mix.execute vs B k 1 P L L read).1)
    let bs := twigGrid a.k a.K a.Z L (min M n) a.bs (stretchRows a.qs) rows
    let jobs := (UnitBox.wireSplit a.v).2
    (∃ H : Finset (Fin n), bs = packedMask H) ∧
    ∃ ys : List ℚ, limbRecord a.k a.Z (min B n) bs a.qs ys = jobs ∧
      (UnitBox.wireRow ys).length ≤ jobs.length ∧
      (1 < limbCount (128*a.Z) bs a.qs → ∃ src : Query (Fin n), ys = denseRows src) := by
  intro a k L M vs get grid ds rows bs jobs
  let nd := List.nodup_finRange n
  let f := fun P => retainExecute nd B k 1 P L L read
  let H := (heavyScan vs grid.1.2 (retainCache nd grid.1.2 grid.2 f).1 (blank (grid.2.map viewPass))).1
  let Q := (indexedPack vs get (scaleWord k Z).1.1 (enumerate vs H)).1.1
  have lab : (fun P => (Mix.execute vs B k 1 P L L read).1) =
      fun P => (retainView (f P)).1 := by
    funext P
    have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
    rw [← indexedExecute_eq all nd B k 1 P L L read (Nat.le_add_left _ _)]
    exact (retainExecute_spec all nd B k 1 P L L read).1.symm
  have mask : bs = packedMask H := by
    unfold bs rows
    rw [lab]
    exact twig_grid read S k K Z L M f
  refine ⟨⟨H,mask⟩,?_⟩
  have j : jobs = jobRecords read Q H B r Z := by
    unfold jobs a nodeTask
    simp only [← reply_pair,UnitBox.wire_split]
    rfl
  obtain ⟨ys,eq,b,src⟩ := limb_record read H B r Z
  rw [mask,j]
  refine ⟨ys,eq,b,?_⟩
  change 1 < limbCount (128*Z) (packedMask H) (denseRows read) → _
  rw [← show (scaleWord k Z).1.1 = 128*Z by rw [scaleWord_eq],limb_count]
  exact src

#print axioms twig_children
#print axioms twig_node
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
