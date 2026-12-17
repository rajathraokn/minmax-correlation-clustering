import CorrelationClustering.AstraDeviceInit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem erase_count (a t z v : Tape) :
    drive counter (z.length+1) (.clear,a,t,z,v) = some (.move,a,t,[],v) := by
  induction z with
  | nil => rfl
  | cons _ z ih => exact ih

#print axioms erase_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem move_size (n : ℕ) (a t v : Tape) :
    drive counter (n+1) (.move,a,unary n ++ (false::t),[],v) =
      some (.back none,a,t,[],unary n ++ v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) = true::unary n from List.replicate_succ ..,List.cons_append,
      show true::unary n = unary n ++ [true] by
        rw [← show unary (n+1) = true::unary n from List.replicate_succ ..]
        exact List.replicate_add ..,List.append_assoc]
    exact ih (true::v)

#print axioms move_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem end_count (n : ℕ) (x t v : Tape) :
    let w := x.length
    Stops counter (.next false,[],unary n ++ (false::protect x.reverse t),Bits.field w 0,v)
      (.done,[false],t,x,unary n ++ (false::v)) (3*w+n+4) := by
  intro w
  have h := erase_count [false] (unary n ++ (false::protect x.reverse t))
    (Bits.field w 0) (false::v)
  rw [field_length] at h
  have g := move_size n [false] (protect x.reverse t) (false::v)
  have f := tick_back none x.reverse [false] t [] (unary n ++ (false::v))
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at f
  refine ⟨?_,rfl⟩
  rw [show 3*w+n+4 = (w+1+(n+1+(2*w+1)))+1 by omega]
  change drive counter (w+1+(n+1+(2*w+1)))
    (.clear,[false],unary n ++ (false::protect x.reverse t),Bits.field w 0,false::v) = _
  rw [drive_join _ h,drive_join _ g]
  exact f

#print axioms end_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
