import CorrelationClustering.AstraDeviceHeavyHeader

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem header_run (x y a z v : Tape) :
    let r := protect x (protect y a)
    Stops heavyHeader (.start,r,[],z,v)
      (.done,protect r [],[false],false::(unary (2*x.length) ++ (false::z)),
        false::(y.reverse ++ v)) (3*r.length+3) := by
  intro r
  let s := unary (2*x.length) ++ (false::z)
  have st : drive heavyHeader 1 (.start,r,[],z,v) =
      some (.width,r,[],false::z,v) := rfl
  have h := header_width x (protect y a) [] (false::z) v
  rw [List.append_nil] at h
  have g := header_mask y a (protect x []).reverse s v
  have b := header_rest a ((protect y []).reverse ++ (protect x []).reverse) s (y.reverse ++ v)
  have eq : r.reverse = a.reverse ++ ((protect y []).reverse ++ (protect x []).reverse) := by
    simp [r,protect,List.reverse_append,List.append_assoc]
  rw [← eq] at b
  have d := header_send r.reverse [] s (y.reverse ++ v)
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at d
  have len : r.length = 2*x.length+1+(2*y.length+1+a.length) := by
    unfold r
    rw [protect_length,protect_length]
  rw [show 3*r.length+3 = 1+((2*x.length+1)+((2*y.length+1)+(a.length+1+(2*r.length+1))))
    by omega]
  exact stops_after st (stops_after h (stops_after g (stops_after b d)))

#print axioms header_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem heavy_header (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) (z v : Tape) :
    let r := sourceRecords ps U tab
    Stops heavyHeader (.start,r,[],z,v)
      (.done,protect r [],[false],false::heavyWidth n z,false::(packedMask U ++ v))
      (3*r.length+3) := by
  have h := header_run (wordBits (n := n) none) (packedMask U).reverse
    (childRecords tab (passRecords ps)) z v
  dsimp only at h
  rw [List.reverse_reverse,show (wordBits (n := n) none).length = labelWidth n by
    exact field_length _ _] at h
  exact h

#print axioms heavy_header
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
