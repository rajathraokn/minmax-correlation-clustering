import CorrelationClustering.AstraDeviceHuskPairs

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def huskLayer (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :=
  let us := localRemain k K Z bs xs
  huskOptions (huskWords k K Z bs xs) ++ (touchHeader bs.length []).reverse ++
    (huskPairs bs us).reverse

theorem husk_layer (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    huskLayer k K Z (packedMask S) (stretchRows (denseRows read)) =
      layerSuffix S grid.1.2 (sourceValue grid.1.1.val) [] := by
  intro vs get m u grid
  have len : (packedMask S).length = n := by simp [packedMask]
  rw [huskLayer,husk_words read S k K Z L M,husk_options,gate_grid read S k K Z L M,
    husk_pairs,len,layerSuffix,hitSuffix,List.reverse_append,optionFeed,List.reverse_reverse]

#print axioms husk_layer
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
