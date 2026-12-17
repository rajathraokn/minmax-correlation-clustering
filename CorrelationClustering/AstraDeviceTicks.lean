import CorrelationClustering.AstraDeviceTick

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem tick {up : Bool} {w i j : ℕ} (a t v : Tape)
    (h : ripple up true (Bits.field w i) = Bits.field w j) :
    drive counter (4*w+2) (.read up true,a,protect [] t,Bits.field w i,emitBits up [] v) =
      some (.next up,a,t,Bits.field w j,emitBits up (Bits.field w i).reverse v) := by
  have f := tick_read up true (Bits.field w i) [] [] a t v
  rw [h,field_length,List.append_nil,List.append_nil] at f
  have g := tick_back (some up) (Bits.field w j).reverse a t []
    (emitBits up (Bits.field w i).reverse v)
  rw [List.length_reverse,field_length,List.reverse_reverse,List.append_nil] at g
  rw [show 4*w+2 = 2*w+1+(2*w+1) by omega,drive_join _ f]
  exact g

#print axioms tick
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem tick_up (w i : ℕ) (a t v : Tape) :
    drive counter (4*w+3) (.next true,true::a,t,Bits.field w i,v) =
      some (.next true,a,t,Bits.field w (i+1),true::v) := by
  exact tick a t (true::v) (ripple_inc w i)

#print axioms tick_up
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem tick_down (w i : ℕ) (a t v : Tape) :
    drive counter (4*w+4) (.next false,true::a,t,Bits.field w (i+1),v) =
      some (.next false,a,true::t,Bits.field w i,protect (Bits.field w (i+1)).reverse v) := by
  exact tick a (true::t) v (ripple_dec w i)

#print axioms tick_down
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
