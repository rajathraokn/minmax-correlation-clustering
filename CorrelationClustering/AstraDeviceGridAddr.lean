import CorrelationClustering.AstraDeviceAddrRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def addrAt (get : Fin n → Fin n → ℚ × ℕ) (j u : ℕ) (i c : Fin n) : AddrCell n :=
  let z := (neighbors j).1
  (i,c,(probeAt get z.2 u i c).1,(probeAt get z.1 u i c).1)

def gridAddr (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let T := (enumerate xs S).toFinset
  let a := meterScan (indexedScore xs get T T u k m) (ticks m)
  let j := a.1.1.1.getD 0
  let cs := gridCenters get S m u k
  xs.map fun i => cs.map (addrAt get j u i)

theorem grid_addr (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    addrResults (gridAddr get S m u k) = gridProbes get S m u k := by
  simp only [addrResults,gridAddr,List.map_map,Function.comp_def]
  rfl

def addrMasks := seqTable scanAddr emitFrames (fun _ => .emit false)

theorem addr_masks (rs : List (List (AddrCell n))) (t z v : Tape) :
    let rows := (addrResults rs).map probeLine
    Stops addrMasks (.inl .start,leftRows rs [],rightRows rs t,z,v)
      (.inr .done,protect (rows.map Prod.fst) [],protect (rows.map ringFlag) t,z,v)
      (5*rs.length+addrUnit n*probeCount (addrResults rs)+4) := by
  intro rows
  have g := scan_addr rs [] t z v
  have h := emit_frames (rows.map Prod.fst).reverse (rows.map ringFlag).reverse (by simp) [] t z v
  rw [List.reverse_reverse,List.reverse_reverse,List.length_reverse,List.length_map,
    show rows.length = rs.length by simp [rows,addrResults]] at h
  rw [show 5*rs.length+addrUnit n*probeCount (addrResults rs)+4 =
    3*rs.length+addrUnit n*probeCount (addrResults rs)+2+1+(2*rs.length+1) by omega]
  exact seq_stops (q := emitFrames) (fun _ => .emit false) g h

theorem addr_mask_grid (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (t z v : Tape) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    let rs := gridAddr get S m u k
    Stops addrMasks (.inl .start,leftRows rs [],rightRows rs t,z,v)
      (.inr .done,protect (packedMask S) [],protect (packedMask grid.1.2) t,z,v)
      (5*n+addrUnit n*(n*S.card)+4) := by
  have h := addr_masks (gridAddr get S m u k) t z v
  dsimp only at h
  obtain ⟨s,w⟩ := grid_masks get S m u L k M
  rw [grid_addr,grid_probes,s,w,(grid_probe_size get S m u k).2,
    show (gridAddr get S m u k).length = n by simp [gridAddr]] at h
  exact h

#print axioms grid_addr
#print axioms addr_masks
#print axioms addr_mask_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
