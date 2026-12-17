import CorrelationClustering.AstraDeviceSerialRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def serialMasks := seqTable scanSerial emitFrames (fun _ => .emit false)

theorem serial_masks (rs : List (List (AddrCell n))) (ok : serialOrder 0 rs) (t z v : Tape) :
    let rows := (addrResults rs).map probeLine
    Stops serialMasks (.inl .start,serialRows rs [],rightRows rs t,serialSeed n z,v)
      (.inr .done,protect (rows.map Prod.fst) [],protect (rows.map ringFlag) t,z,v)
      ((rowSerialCost n+2)*rs.length+serialUnit n*probeCount (addrResults rs)+8*labelWidth n+9) := by
  intro rows
  have g := scan_serial rs ok [] t z v
  have h := emit_frames (rows.map Prod.fst).reverse (rows.map ringFlag).reverse (by simp) [] t z v
  rw [List.reverse_reverse,List.reverse_reverse,List.length_reverse,List.length_map,
    show rows.length = rs.length by simp [rows,addrResults]] at h
  rw [show (rowSerialCost n+2)*rs.length+serialUnit n*probeCount (addrResults rs)+8*labelWidth n+9 =
    rowSerialCost n*rs.length+serialUnit n*probeCount (addrResults rs)+8*labelWidth n+7+1+
    (2*rs.length+1) by rw [Nat.add_mul]; omega]
  exact seq_stops (q := emitFrames) (fun _ => .emit false) g h

theorem serial_order (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    serialOrder 0 (gridAddr get S m u k) := by
  intro j hj p hp
  simp only [gridAddr,List.getElem_map,List.getElem_finRange,List.mem_map] at hp
  obtain ⟨c,_,rfl⟩ := hp
  exact (Nat.zero_add j).symm

theorem serial_mask_grid (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (t z v : Tape) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    let rs := gridAddr get S m u k
    Stops serialMasks (.inl .start,serialRows rs [],rightRows rs t,serialSeed n z,v)
      (.inr .done,protect (packedMask S) [],protect (packedMask grid.1.2) t,z,v)
      ((rowSerialCost n+2)*n+serialUnit n*(n*S.card)+8*labelWidth n+9) := by
  have h := serial_masks _ (serial_order get S m u k) t z v
  dsimp only at h
  obtain ⟨s,w⟩ := grid_masks get S m u L k M
  rw [grid_addr,grid_probes,s,w,(grid_probe_size get S m u k).2,
    show (gridAddr get S m u k).length = n by simp [gridAddr]] at h
  exact h

#print axioms serial_masks
#print axioms serial_order
#print axioms serial_mask_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
