import CorrelationClustering.AstraDeviceCensus

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cs_sx (x t a c d : Tape) :
    drive census (3 * x.length) (CensusPC.x0, a, protect x t, c, d)
      = some (CensusPC.x0, a, false :: t, c, csStash x d) := by
  induction x generalizing d with
  | nil => rfl
  | cons b x ih =>
    have h : drive census 3 (CensusPC.x0, a, protect (b :: x) t, c, d)
        = some (CensusPC.x0, a, protect x t, c, true :: b :: d) := by cases b <;> rfl
    exact cs_cat h (ih (true :: b :: d)) (by have e : (b :: x).length = x.length + 1 := rfl; omega)

#print axioms cs_sx
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cs_sy (x t a c d : Tape) :
    drive census (3 * x.length) (CensusPC.y0, a, protect x t, c, d)
      = some (CensusPC.y0, a, false :: t, c, csStash x d) := by
  induction x generalizing d with
  | nil => rfl
  | cons b x ih =>
    have h : drive census 3 (CensusPC.y0, a, protect (b :: x) t, c, d)
        = some (CensusPC.y0, a, protect x t, c, true :: b :: d) := by cases b <;> rfl
    exact cs_cat h (ih (true :: b :: d)) (by have e : (b :: x).length = x.length + 1 := rfl; omega)

#print axioms cs_sy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem cs_sw (x t a c d : Tape) :
    drive census (3 * x.length) (CensusPC.w0, a, protect x t, c, d)
      = some (CensusPC.w0, a, false :: t, c, csStash x d) := by
  induction x generalizing d with
  | nil => rfl
  | cons b x ih =>
    have h : drive census 3 (CensusPC.w0, a, protect (b :: x) t, c, d)
        = some (CensusPC.w0, a, protect x t, c, true :: b :: d) := by cases b <;> rfl
    exact cs_cat h (ih (true :: b :: d)) (by have e : (b :: x).length = x.length + 1 := rfl; omega)

#print axioms cs_sw
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
