import CorrelationClustering.AstraDeviceLimbRecord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem limb_node (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    let a := nodeTask read S B r K Z
    let jobs := (UnitBox.wireSplit a.v).2
    ∃ (H : Finset (Fin n)) (ys : List ℚ),
      limbRecord a.k a.Z (min B n) (packedMask H) a.qs ys = jobs ∧
      (UnitBox.wireRow ys).length ≤ jobs.length ∧
      (1 < limbCount (128*a.Z) (packedMask H) a.qs → ∃ src : Query (Fin n), ys = denseRows src) := by
  intro a jobs
  let k := (startWord n r).1.1
  let vs := List.finRange n
  let get := (meterMatrix vs read).1
  have e : ∃ H : Finset (Fin n), jobs = jobRecords read
      (indexedPack vs get (scaleWord k Z).1.1 (enumerate vs H)).1.1 H B r Z := by
    unfold jobs a nodeTask
    simp only [← reply_pair,UnitBox.wire_split]
    exact ⟨_,rfl⟩
  obtain ⟨H,h⟩ := e
  obtain ⟨ys,eq,b,src⟩ := limb_record read H B r Z
  rw [h]
  refine ⟨H,ys,eq,b,?_⟩
  change 1 < limbCount (128*Z) (packedMask H) (denseRows read) → _
  rw [← show (scaleWord k Z).1.1 = 128*Z by rw [scaleWord_eq],limb_count]
  exact src

#print axioms limb_node
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
