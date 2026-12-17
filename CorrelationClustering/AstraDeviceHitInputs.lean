import CorrelationClustering.AstraDeviceHitRestore

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem hit_tail (a t z v : Tape) :
    drive hitRestore (t.length+1) (.tail,a,t,z,v) =
      some (.digits,a,[],t.reverse ++ z,v) := by
  induction t generalizing z with
  | nil => rfl
  | cons b t ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::z)

#print axioms hit_tail
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem hit_digits_out (a t z v : Tape) :
    drive hitRestore (v.length+1) (.digits,a,t,z,v) =
      some (.rows,a,v.reverse ++ t,z,[]) := by
  induction v generalizing t with
  | nil => rfl
  | cons b v ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::t)

#print axioms hit_digits_out
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem hit_matrix_out (a t z v : Tape) :
    Stops hitRestore (.rows,a,t,z,v) (.done,[],t,z,a.reverse ++ v) (a.length+1) := by
  induction a generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b a ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ⟨(ih (b::v)).1,rfl⟩

#print axioms hit_matrix_out
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def hitRestoreTime (read : Query (Fin n)) (Z : ℕ) (z v : Tape) :=
  v.length+3*(matrixInput read).length+3*(scaleTape Z).length+z.length+6

theorem hit_inputs (read : Query (Fin n)) (Z : ℕ) (z v : Tape) :
    Stops hitRestore (.labels,[],savedTapes read Z z,[],v)
      (.done,[],scaleTape Z,z.reverse ++ v.reverse,matrixInput read)
      (hitRestoreTime read Z z v) := by
  let m := matrixInput read
  let s := scaleTape Z
  let u := z.reverse ++ v.reverse
  have a := hit_labels [] (savedTapes read Z z) [] v
  have b := hit_matrix_in m [] (protect s z) v.reverse []
  have c := hit_digits_in s m.reverse z v.reverse []
  have d := hit_tail m.reverse z v.reverse s.reverse
  have e := hit_digits_out m.reverse [] u s.reverse
  have f := hit_matrix_out m.reverse s u []
  rw [List.append_nil] at a b c
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at e f
  rw [show hitRestoreTime read Z z v = v.length+1+(2*m.length+1+(2*s.length+1+
    (z.length+1+(s.length+1+(m.length+1))))) by unfold hitRestoreTime m s; omega]
  exact stops_after a (stops_after b (stops_after c (stops_after d (stops_after e f))))

#print axioms hit_inputs
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
