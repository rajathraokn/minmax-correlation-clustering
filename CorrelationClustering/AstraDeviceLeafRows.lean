import CorrelationClustering.AstraDeviceLeafTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem leaf_rows (xs : List (Fin n)) (t z v : Tape) :
    drive leafTable (xs.length*(3*labelWidth n+2)+1)
      (.next,unary xs.length ++ [false],t,z,candidates xs v) =
        some (.drain,[],t,writtenIds xs z,v) := by
  induction xs generalizing z with
  | nil => rw [List.length_nil,zero_mul]; rfl
  | cons i xs ih =>
    let x := wordBits (some i)
    have g := leaf_mark x.reverse (unary xs.length ++ [false]) t (false::z) (candidates xs v)
    rw [List.length_reverse,show x.length = labelWidth n from field_length _ _,
      List.reverse_reverse,← tagged_protect] at g
    rw [List.length_cons,Nat.succ_mul,show xs.length*(3*labelWidth n+2)+(3*labelWidth n+2)+1 =
      3*labelWidth n+1+(xs.length*(3*labelWidth n+2)+1)+1 by omega]
    exact (drive_join _ g _).trans (ih (protect x z))

#print axioms leaf_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem leaf_drain (a t z v : Tape) :
    drive leafTable (z.length+1) (.drain,a,t,z,v) = some (.out,z.reverse ++ a,t,[],v) := by
  induction z generalizing a with
  | nil => rfl
  | cons b z ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact ih (b::a)

#print axioms leaf_drain
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem leaf_out (a t v : Tape) :
    Stops leafTable (.out,a,t,[],v) (.done,[],t,[],a.reverse ++ v) (a.length+1) := by
  induction a generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b a ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact ⟨(ih (b::v)).1,rfl⟩

#print axioms leaf_out
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem leaf_write (ids : List (Fin n)) (v : Tape) :
    writtenIds ids [] ++ v = writtenIds ids v := by
  have gen (xs : List (Fin n)) (t : Tape) :
      writtenIds xs t ++ v = writtenIds xs (t ++ v) := by
    induction xs generalizing t with
    | nil => rfl
    | cons i xs ih => simp only [writtenIds,ih,protect,List.append_assoc]
  exact gen ids []

#print axioms leaf_write
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
