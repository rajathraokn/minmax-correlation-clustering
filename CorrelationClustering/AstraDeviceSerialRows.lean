import CorrelationClustering.AstraDeviceSerialCell

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def serialOrder (k : ℕ) (rs : List (List (AddrCell n))) :=
  ∀ j (hj : j < rs.length), ∀ p ∈ rs[j], p.1.val = k+j

theorem serial_rows (k : ℕ) (rs : List (List (AddrCell n))) (ok : serialOrder k rs)
    (ys ws a t z v : Tape) :
    let rows := (addrResults rs).map probeLine
    let w := labelWidth n
    drive scanSerial (rowSerialCost n*rs.length+serialUnit n*probeCount (addrResults rs)+2*w+2)
      (.rows,serialRows rs a,rightRows rs t,protect (Bits.field w (k+1)) (protect ys z),protect ws v) =
      some (.done,a,t,protect ((rows.map Prod.fst).reverse ++ ys) z,
        protect ((rows.map ringFlag).reverse ++ ws) v) := by
  induction rs generalizing k ys ws with
  | nil =>
    have h := serial_clear (Bits.field (labelWidth n) (k+1)) a t (protect ys z) (protect ws v)
    rw [field_length] at h
    simp only [addrResults,probeCount,List.map_nil,List.length_nil,mul_zero,zero_add,List.sum_nil,
      List.reverse_nil,List.nil_append]
    exact h
  | cons xs rs ih =>
    have first : ∀ p ∈ xs, p.1.val = k := ok 0 (by simp)
    have rest : serialOrder (k+1) rs := by
      intro j hj p hp
      rw [show k+1+j = k+(j+1) by omega]
      exact ok (j+1) (by simpa using hj) p (by simpa using hp)
    have g := serial_line k xs first (serialRows rs a) (rightRows rs t) (protect ys z) (protect ws v)
    let row := probeLine (xs.map cellResult)
    have eq : probeCount (addrResults (xs::rs)) = xs.length+probeCount (addrResults rs) := by
      simp only [probeCount,addrResults,List.map_cons,List.sum_cons,List.length_map]
    dsimp only
    rw [eq,List.length_cons,Nat.mul_succ,Nat.mul_add (serialUnit n),show
      rowSerialCost n*rs.length+rowSerialCost n+(serialUnit n*xs.length+
        serialUnit n*probeCount (addrResults rs))+2*labelWidth n+2 =
      rowSerialCost n+serialUnit n*xs.length+
        (rowSerialCost n*rs.length+serialUnit n*probeCount (addrResults rs)+2*labelWidth n+2) by omega]
    simp only [addrResults,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (drive_join scanSerial g _).trans (ih (k+1) rest (row.1::ys) (ringFlag row::ws))

def serialSeed (n : ℕ) (z : Tape) := protect (Bits.field (labelWidth n) 0) (false::z)

theorem scan_serial (rs : List (List (AddrCell n))) (ok : serialOrder 0 rs) (a t z v : Tape) :
    let rows := (addrResults rs).map probeLine
    Stops scanSerial (.start,serialRows rs a,rightRows rs t,serialSeed n z,v)
      (.done,a,t,protect (rows.map Prod.fst).reverse z,protect (rows.map ringFlag).reverse v)
      (rowSerialCost n*rs.length+serialUnit n*probeCount (addrResults rs)+8*labelWidth n+7) := by
  have g := serial_roll none (labelWidth n) 0 (serialRows rs a) (rightRows rs t) (false::z) (false::v)
  have h := serial_rows 0 rs ok [] [] a t z v
  dsimp only at h
  rw [List.append_nil,List.append_nil] at h
  refine ⟨?_,rfl⟩
  rw [show rowSerialCost n*rs.length+serialUnit n*probeCount (addrResults rs)+8*labelWidth n+7 =
    6*labelWidth n+4+(rowSerialCost n*rs.length+serialUnit n*probeCount (addrResults rs)+
    2*labelWidth n+2)+1 by omega]
  exact (drive_join scanSerial g _).trans h

#print axioms serial_rows
#print axioms scan_serial
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
