import CorrelationClustering.AstraDeviceSerialPrep

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def flagStream : List (List (Bool × Bool)) → Tape → Tape
  | [],a => false::a
  | xs::rs,a => true::ringCells xs (flagStream rs a)

def gridFlags (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let T := (enumerate xs S).toFinset
  let a := meterScan (indexedScore xs get T T u k m) (ticks m)
  let z := (neighbors (a.1.1.1.getD 0)).1
  let cs := gridCenters get S m u k
  xs.map fun i => cs.map fun c => ((probeAt get z.2 u i c).1,(probeAt get z.1 u i c).1)

theorem serial_flags (rs : List (List (AddrCell n))) (a : Tape) :
    serialRows rs a = flagStream (rs.map (List.map fun p => p.2.2)) a := by
  have eq (xs : List (AddrCell n)) (u : Tape) :
      serialCells xs u = ringCells (xs.map fun p => p.2.2) u := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨i,c,o,b⟩ := x
      simp only [serialCells,List.map_cons,ringCells,ih]
  induction rs with
  | nil => rfl
  | cons xs rs ih => rw [serialRows,eq,ih,List.map_cons,flagStream]

theorem grid_flags (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) (a : Tape) :
    flagStream (gridFlags get S m u k) a = serialRows (gridAddr get S m u k) a := by
  simp only [serial_flags,gridFlags,gridAddr,List.map_map,Function.comp_def,addrAt]

theorem flag_length (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) (a : Tape) :
    (flagStream (gridFlags get S m u k) a).length = n*(3*S.card+2)+1+a.length := by
  have calcLen (rs : List (List (Bool × Bool))) (h : ∀ xs ∈ rs, xs.length = S.card) :
      (flagStream rs a).length = rs.length*(3*S.card+2)+1+a.length := by
    induction rs with
    | nil => simp [flagStream,Nat.add_comm]
    | cons xs rs ih =>
      rw [flagStream,List.length_cons,ring_cells,h _ List.mem_cons_self,
        ih (fun ys hy => h _ (List.mem_cons_of_mem _ hy)),List.length_cons]
      ring
  rw [calcLen]
  · simp [gridFlags]
  · intro xs hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [List.length_map]
    exact (grid_centers get S m u k).1

#print axioms serial_flags
#print axioms grid_flags
#print axioms flag_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
