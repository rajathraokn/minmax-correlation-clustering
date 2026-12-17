import CorrelationClustering.AstraDeviceShift

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Lay out a guarded row lookup while retaining a full input to the
scan. The two unused stacks of the row machine have empty frames. -/
theorem route_read (p t x u : Tape) :
    Stops router ((.parkKey,.begin),p,t,protect x x,u)
      ((.done,.begin),protect x p,t,false::protect x [],false::protect u [])
      (11*x.length+5*u.length+13) := by
  let w := protect x p
  let z := protect x []
  have h := route_frame .parkKey rfl (by intro e; cases e) (by intro e; cases e) x x t p u
  have i := route_frame .moveKey rfl (by intro e; cases e) (by intro e; cases e) x.reverse t p x u
  have j := route_raw .parkThird rfl x t w u
  have k := route_frame .wrapThird rfl (by intro e; cases e) (by intro e; cases e) x.reverse t [] w u
  have m := route_raw .parkFourth rfl u t w z
  have q := route_frame .wrapFourth rfl (by intro e; cases e) (by intro e; cases e) u.reverse t [] w z
  simp only [List.reverse_reverse,List.length_reverse] at i k q
  have halt : Stops router ((.seal,.begin),w,t,z,protect u [])
      ((.done,.begin),w,t,false::z,false::protect u []) 1 := ⟨rfl,rfl⟩
  rw [show 11*x.length+5*u.length+13 = (3*x.length+2)+((3*x.length+2)+
    ((2*x.length+2)+((3*x.length+2)+((2*u.length+2)+((3*u.length+2)+1))))) by omega]
  exact stops_after h (stops_after i (stops_after j (stops_after k (stops_after m
    (stops_after q halt)))))

#print axioms route_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Move a lookup result below the first mask so it survives both branches. -/
theorem route_label (y p t x u : Tape) :
    Stops router ((.parkLabel,.begin),protect y p,t,x,u)
      ((.done,.begin),protect p (protect y []),t,x,u) (6*y.length+5*p.length+8) := by
  have h := route_frame .parkLabel rfl (by intro e; cases e) (by intro e; cases e) y p t x u
  have i := route_raw .parkMask rfl p x (protect y.reverse t) u
  have j := route_frame .saveLabel rfl (by intro e; cases e) (by intro e; cases e) y.reverse t [] (protect p.reverse x) u
  have k := route_frame .saveMask rfl (by intro e; cases e) (by intro e; cases e) p.reverse x (protect y []) t u
  simp only [List.reverse_reverse,List.length_reverse] at j k
  rw [show 6*y.length+5*p.length+8 = (3*y.length+2)+((2*p.length+2)+
    ((3*y.length+2)+(3*p.length+2))) by omega]
  exact stops_after h (stops_after i (stops_after j ⟨k,rfl⟩))

#print axioms route_label
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
