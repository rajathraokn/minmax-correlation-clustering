import CorrelationClustering.AstraDeviceRoute

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem raw_shift (l : Leg) (x y a b z : Tape) :
    drive router (2*x.length+1) (atLeg l .raw x (protect y z) a b) =
      some ((nextLeg l,.begin),layout (route l) [] (protect (x.reverse ++ y) z) a b) := by
  induction x generalizing y with
  | nil => cases l <;> rfl
  | cons c x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [drive,route_step l .raw .mark _ _ _ _ .pop (.push c) (by rw [router,route_tip]; rfl),
      Option.some_bind,drive,route_step l .mark .raw _ _ _ _ .stay (.push true) (by rw [router]),Option.some_bind]
    exact ih (c::y)

#print axioms raw_shift
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem frame_shift (l : Leg) (x y a b t z : Tape) :
    drive router (3*x.length+1) (atLeg l .test (protect x t) (protect y z) a b) =
      some ((nextLeg l,.begin),layout (route l) t (protect (x.reverse ++ y) z) a b) := by
  induction x generalizing y with
  | nil => cases l <;> rfl
  | cons c x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [drive,route_step l .test .payload _ _ _ _ .pop .stay (by rw [router,route_tip]; rfl),
      Option.some_bind,drive,route_step l .payload .stamp _ _ _ _ .pop (.push c)
        (by rw [router,route_tip]; rfl),Option.some_bind,
      drive,route_step l .stamp .test _ _ _ _ .stay (.push true) (by rw [router]),Option.some_bind]
    exact ih (c::y)

#print axioms frame_shift
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem shift_start (l : Leg) (live : l ≠ .done) (move : l ≠ .seal) (x y a b : Tape) :
    step router (atLeg l .begin x y a b) = some (atLeg l (mode l) x (protect [] y) a b) := by
  cases l <;> first | rfl | contradiction

#print axioms shift_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem route_raw (l : Leg) (raw : mode l = .raw) (x y a b : Tape) :
    drive router (2*x.length+2) (atLeg l .begin x y a b) =
      some ((nextLeg l,.begin),layout (route l) [] (protect x.reverse y) a b) := by
  rw [drive,shift_start l (by rintro rfl; contradiction) (by rintro rfl; contradiction),
    raw,Option.some_bind]
  simpa only [List.append_nil] using raw_shift l x [] a b y

#print axioms route_raw
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem route_frame (l : Leg) (fr : mode l = .test) (live : l ≠ .done) (move : l ≠ .seal)
    (x t y a b : Tape) :
    drive router (3*x.length+2) (atLeg l .begin (protect x t) y a b) =
      some ((nextLeg l,.begin),layout (route l) t (protect x.reverse y) a b) := by
  rw [drive,shift_start l live move,fr,Option.some_bind]
  simpa only [List.append_nil] using frame_shift l x [] a b t y

#print axioms route_frame
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
