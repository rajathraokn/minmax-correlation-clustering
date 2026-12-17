import CorrelationClustering.AstraDeviceScanWindow

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def gridProbes (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let pts := enumerate xs S
  let T := pts.toFinset
  let a := meterScan (indexedScore xs get T T u k m) (ticks m)
  let j := a.1.1.1.getD 0
  let w := indexedWindow xs get T j u
  let cs := (Ratio.order xs w.1.1 w.1.2 pts.length pts T).1.1
  xs.map fun i => cs.map (cellProbes get j u i)

theorem grid_probes (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    (gridProbes get S m u k).map probeLine = gridTests get S m u k := by
  have eq := enum_eq (fun i : Fin n => List.mem_finRange i) S
  simp only [gridProbes,gridTests,ringRows,List.map_map]
  apply List.map_eq_map_iff.mpr
  intro i _
  simp only [Function.comp_def]
  generalize (meterScan _ _).1.1.1.getD 0 = j
  simp only [eq]
  apply probe_line
  let w := indexedWindow (List.finRange n) get S j u
  simpa only [eq] using (order_set w.1.1 w.1.2 S).1

theorem grid_probe_size (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let rs := gridProbes get S m u k
    rs.length = n ∧ probeCount rs = n*S.card := by
  intro rs
  refine ⟨by simp [rs,gridProbes],?_⟩
  have len (xs : List (Fin n)) (cs : List (Fin n)) (j : ℕ) :
      probeCount (xs.map fun i => cs.map (cellProbes get j u i)) = xs.length*cs.length := by
    induction xs with
    | nil => simp [probeCount]
    | cons x xs ih =>
      rw [List.map_cons,show ∀ x ys, probeCount (x::ys) = x.length+probeCount ys from
        fun _ _ => rfl,ih,List.length_map,List.length_cons,Nat.succ_mul,add_comm]
  dsimp only [rs,gridProbes]
  rw [len,List.length_finRange]
  exact congrArg (n * ·) (order_set _ _ S).2

def windowMasks := seqTable scanWindow emitFrames (fun _ => .emit false)

theorem window_masks (rs : List (List QueryCell)) (t z v : Tape) :
    let rows := rs.map probeLine
    Stops windowMasks (.inl .start,probeTape rs [],t,z,v)
      (.inr .done,protect (rows.map Prod.fst) [],protect (rows.map ringFlag) t,z,v)
      (5*rs.length+4*probeCount rs+4) := by
  intro rows
  have g := scan_window rs [] t z v
  have h := emit_frames (rows.map Prod.fst).reverse (rows.map ringFlag).reverse (by simp) [] t z v
  rw [List.reverse_reverse,List.reverse_reverse,List.length_reverse,List.length_map,
    show rows.length = rs.length from List.length_map probeLine] at h
  rw [show 5*rs.length+4*probeCount rs+4 =
    3*rs.length+4*probeCount rs+2+1+(2*rs.length+1) by omega]
  exact seq_stops (q := emitFrames) (fun _ => .emit false) g h

#print axioms grid_probes
#print axioms grid_probe_size
#print axioms window_masks
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
