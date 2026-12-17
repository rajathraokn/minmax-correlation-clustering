import CorrelationClustering.AstraDeviceChildMeasure

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_width (x a t z v : Tape) :
    drive measureIds (2*x.length+1) (.width,a,protect x t,z,v) =
      some (.back,a,false::t,blanks x.length ++ z,(tagged x).reverse ++ v) := by
  induction x generalizing z v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
      show blanks (x.length+1) ++ z = blanks x.length ++ (false::z) by
        simp [blanks,List.replicate_add,List.append_assoc]]
    change _ = some (_,_,_,_,(true::b::tagged x).reverse ++ v)
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
    exact ih (false::z) (b::true::v)

#print axioms child_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_width_back (a t z v : Tape) :
    Stops measureIds (.back,a,t,z,v) (.done,a,v.reverse ++ t,z,[]) (v.length+1) := by
  induction v generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ⟨(ih (b::t)).1,rfl⟩

#print axioms child_width_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_size (xs : List (Fin n)) (a t : Tape) (h : xs ≠ []) :
    Stops measureIds (.width,a,idStream xs t,[],[])
      (.done,a,idStream xs t,wordBits (n := n) none,[]) (2*labelWidth n+1+(2*labelWidth n+1)) := by
  cases xs with
  | nil => contradiction
  | cons i xs =>
    let x := wordBits (some i)
    have w : x.length = labelWidth n := field_length _ _
    have b : (tagged x).length = 2*labelWidth n := by
      have l := protect_length x []
      rw [tagged_protect,List.length_append,w] at l
      simp only [List.length_cons,List.length_nil] at l
      omega
    have g := child_width x a (idStream xs t) [] []
    have r := child_width_back a (false::idStream xs t) (blanks (labelWidth n)) (tagged x).reverse
    rw [List.reverse_reverse,List.length_reverse,b,← tagged_protect] at r
    rw [w,List.append_nil,List.append_nil] at g
    rw [show wordBits (n := n) none = blanks (labelWidth n) from default_zero _]
    exact stops_after g r

#print axioms child_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
