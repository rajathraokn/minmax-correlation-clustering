import CorrelationClustering.AstraDevicePetalRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def bloomMask (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :=
  let a := nodeTask read S B r K Z
  let L := (scaleWord a.k Z).1.2.1
  let M := (thresholdWord B Z 1).1
  twigGrid a.k K Z L (min M n) (packedMask S) (stretchRows (denseRows read))
    (budRows read S B r K Z)

theorem bloom_mask (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let u := (scaleWord a.k Z).1.1
    ∃ H : Finset (Fin n), bloomMask read S B r K Z = packedMask H ∧
      (UnitBox.wireSplit a.v).2 = jobRecords read
        (indexedPack vs get u (enumerate vs H)).1.1 H B r Z := by
  intro a vs get u
  let k := (startWord n r).1.1
  let L := (scaleWord k Z).1.2.1
  let M := (thresholdWord B Z 1).1
  let grid := (sourceGrid vs get S (count K Z).1 u L k M).1.1.1
  let nd := List.nodup_finRange n
  let f := fun P => retainExecute nd B k 1 P L L read
  let H := (heavyScan vs grid.1.2 (retainCache nd grid.1.2 grid.2 f).1
    (blank (grid.2.map viewPass))).1
  have lab : (fun P => (Mix.execute vs B k 1 P L L read).1) =
      fun P => (retainView (f P)).1 := by
    funext P
    have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
    rw [← indexedExecute_eq all nd B k 1 P L L read (Nat.le_add_left _ _)]
    exact (retainExecute_spec all nd B k 1 P L L read).1.symm
  refine ⟨H,?_,?_⟩
  · dsimp only [bloomMask,budRows]
    rw [lab]
    exact twig_grid read S k K Z L M f
  · unfold a nodeTask
    simp only [← reply_pair,UnitBox.wire_split]
    rfl

theorem bloom_jobs (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (hr : 0 < r) (S : Finset (Fin n)) (B K Z : ℕ) :
    let w := slotQuery r x fee
    let a := nodeTask w S B r K Z
    let bs := bloomMask w S B r K Z
    let ys := petalTransform bs (128*Z) a.qs (List.ofFn x)
    (∃ H : Finset (Fin n), bs = packedMask H) ∧ (∃ src : Query (Fin n), ys = denseRows src) ∧
    limbRecord a.k Z (min B n) bs a.qs ys = (UnitBox.wireSplit a.v).2 := by
  intro w a bs ys
  obtain ⟨H,mask,jobs⟩ := bloom_mask w S B r K Z
  obtain ⟨eq,src⟩ := petal_source r x fee hr H (128*Z)
  refine ⟨⟨H,mask⟩,?_⟩
  unfold ys bs
  rw [mask]
  refine ⟨src,?_⟩
  exact ((congrArg (limbRecord a.k Z (min B n) (packedMask H) a.qs) eq).trans
    (sprig_record w H B r Z)).trans jobs.symm

#print axioms bloom_mask
#print axioms bloom_jobs
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
