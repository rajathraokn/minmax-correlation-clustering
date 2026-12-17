import CorrelationClustering.AstraDeviceIngestRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def passBits : Tape → Tape → Tape
  | [], v => v
  | b::x, v => passBits x (true::b::v)

theorem pass_bits (x v : Tape) : passBits x (false::v) = protect x.reverse v := by
  have aux (a b : Tape) : passBits a (protect b v) = protect (a.reverse ++ b) v := by
    induction a generalizing b with
    | nil => rfl
    | cons d a ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih (d::b)
  simpa only [List.append_nil] using aux x []

#print axioms pass_bits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Emit one inner field under the two surrounding frames. -/
def passField : Tape → Tape → Tape
  | [], v => true::false::true::true::v
  | b::x, v => passField x (true::b::true::true::true::true::true::true::v)

theorem pass_field (x y z v : Tape) :
    passBits (protect (protect x y) z) v =
      passBits (protect y z) (passField x v) := by
  induction x generalizing v with
  | nil => rfl
  | cons d x ih =>
    exact ih (true::d::true::true::true::true::true::true::v)

#print axioms pass_field
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def passChunk (x y v : Tape) :=
  true::false::passField y (passField x (true::true::v))

theorem pass_chunk (x y z v : Tape) :
    passBits (true::protect (protect x (protect y [])) z) v =
      passBits z (passChunk x y v) := by
  rw [passBits,pass_field,pass_field]
  rfl

#print axioms pass_chunk
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
