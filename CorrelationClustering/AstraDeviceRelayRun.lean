import CorrelationClustering.AstraDeviceRelay

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem relay_write (a : Tape) (u p t a3 v : Tape) (b : Bool) :
    drive relay (2 * u.length + 1) (RelayPC.wtag, a, protect u t, a3, b :: protect p v) =
      some (RelayPC.halt, a, t, a3, protect (u.reverse ++ b :: p) v) := by
  induction u generalizing p b with
  | nil => rfl
  | cons c u ih =>
    have h2 : drive relay 2 (RelayPC.wtag, a, protect (c :: u) t, a3, b :: protect p v) =
        some (RelayPC.wtag, a, protect u t, a3, c :: protect (b :: p) v) := rfl
    have hl : (c :: u).length = u.length + 1 := rfl
    have e : 2 * (c :: u).length + 1 = 2 + (2 * u.length + 1) := by omega
    have e1 : (c :: u).reverse ++ b :: p = u.reverse ++ c :: b :: p := by simp
    rw [e, drive_join relay h2, e1]
    exact ih _ _

#print axioms relay_write
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem relay_emit (a : Tape) (x t a3 v : Tape) :
    drive relay (2 * x.length + 1) (RelayPC.wfst, a, protect x t, a3, v) =
      some (RelayPC.halt, a, t, a3, protect x.reverse v) := by
  cases x with
  | nil => rfl
  | cons c x =>
    have h2 : drive relay 2 (RelayPC.wfst, a, protect (c :: x) t, a3, v) =
        some (RelayPC.wtag, a, protect x t, a3, c :: protect [] v) := rfl
    have hl : (c :: x).length = x.length + 1 := rfl
    have e : 2 * (c :: x).length + 1 = 2 + (2 * x.length + 1) := by omega
    have e1 : (c :: x).reverse = x.reverse ++ [c] := by simp
    rw [e, drive_join relay h2, e1]
    exact relay_write a x [] t a3 v c

#print axioms relay_emit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem relay_run (a : Tape) (x t z v : Tape) :
    Stops relay (RelayPC.start, protect x.reverse a, t, z, v)
      (RelayPC.halt, a, t, x ++ z, protect x.reverse v) (4 * x.length + 2) := by
  have h1 := relay_scan a x.reverse t z v
  rw [List.reverse_reverse, List.length_reverse] at h1
  refine ⟨?_, rfl⟩
  have e : 4 * x.length + 2 = (2 * x.length + 1) + (2 * x.length + 1) := by omega
  rw [e, drive_join relay h1]
  exact relay_emit a x t (x ++ z) v

#print axioms relay_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
