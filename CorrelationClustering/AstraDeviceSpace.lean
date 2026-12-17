import CorrelationClustering.AstraDeviceFrame

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem protect_length (x tail : Tape) :
    (protect x tail).length = 2*x.length+1+tail.length := by
  induction x with
  | nil => simp [protect,framed,Nat.add_comm]
  | cons b x ih =>
    change (true::b::protect x tail).length = _
    simp only [List.length_cons,ih]
    omega

#print axioms protect_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
