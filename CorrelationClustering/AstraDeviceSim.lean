import CorrelationClustering.AstraDeviceGuard
import CorrelationClustering.AstraDeviceScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem boxed_run {p : Table Q} (t : Four Tape) {a b : Config Q} {k : ℕ}
    (h : drive p k a = some b) :
    drive (guardTable p) (5*k) (boxed t a) = some (boxed t b) := by
  induction k generalizing a with
  | zero => simp [drive] at h; rw [h]; rfl
  | succ k ih =>
    rw [drive] at h
    cases e : step p a with
    | none => simp [e] at h
    | some c =>
      simp only [e,Option.some_bind] at h
      rw [show 5*(k+1) = 5+5*k by omega,drive_join _ (boxed_move t e)]
      exact ih h

#print axioms boxed_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem boxed_stops {p : Table Q} (t : Four Tape) {a b : Config Q} {k : ℕ}
    (h : Stops p a b k) :
    Stops (guardTable p) (boxed t a) (finished t b) (5*k+2) := by
  exact stops_after (boxed_run t h.1) (boxed_halt t h.2)

#print axioms boxed_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
