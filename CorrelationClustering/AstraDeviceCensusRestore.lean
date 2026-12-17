import CorrelationClustering.AstraDeviceCensusScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cs_ry (x t a c d : Tape) :
    drive census (3 * x.length) (CensusPC.p0, a, false :: t, c, csStash x d)
      = some (CensusPC.p0, a, protect x t, c, d) := by
  induction x generalizing d with
  | nil => rfl
  | cons b x ih =>
    have h : drive census 3 (CensusPC.p0, a, protect x t, c, true :: b :: d)
        = some (CensusPC.p0, a, protect (b :: x) t, c, d) := by cases b <;> rfl
    exact cs_cat (ih (true :: b :: d)) h (by have e : (b :: x).length = x.length + 1 := rfl; omega)

#print axioms cs_ry
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cs_rx (x t a c d : Tape) :
    drive census (3 * x.length) (CensusPC.q0, a, false :: t, c, csStash x d)
      = some (CensusPC.q0, a, protect x t, c, d) := by
  induction x generalizing d with
  | nil => rfl
  | cons b x ih =>
    have h : drive census 3 (CensusPC.q0, a, protect x t, c, true :: b :: d)
        = some (CensusPC.q0, a, protect (b :: x) t, c, d) := by cases b <;> rfl
    exact cs_cat (ih (true :: b :: d)) h (by have e : (b :: x).length = x.length + 1 := rfl; omega)

#print axioms cs_rx
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cs_rw (x t c d : Tape) :
    drive census (3 * x.length) (CensusPC.u0, [], false :: t, c, csStash x d)
      = some (CensusPC.u0, unary x.length, protect x t, c, d) := by
  induction x generalizing d with
  | nil => rfl
  | cons b x ih =>
    have h : drive census 3 (CensusPC.u0, unary x.length, protect x t, c, true :: b :: d)
        = some (CensusPC.u0, unary (b :: x).length, protect (b :: x) t, c, d) := by cases b <;> rfl
    exact cs_cat (ih (true :: b :: d)) h (by have e : (b :: x).length = x.length + 1 := rfl; omega)

#print axioms cs_rw
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
