import CorrelationClustering.AstraDeviceCullActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def huskWords (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :=
  let q := (localTick k K Z bs xs : ℚ)/(128*Z : ℕ)
  let cs := orderedIds k K Z bs xs
  (List.range bs.length).map fun i => choiceWord bs.length (localChoice bs.length i q xs cs)

theorem husk_words (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    let p := sourceValue grid.1.1.val
    huskWords k K Z (packedMask S) (stretchRows (denseRows read)) =
      vs.map (fun x => (wordBits (p x)).reverse) := by
  intro vs get m u grid p
  have len : (packedMask S).length = n := by simp [packedMask]
  obtain ⟨e,g⟩ := choice_score read S k K Z
  have hu : 128*Z = u := by simp [u,scaleWord_eq]
  simp only [huskWords,len,e,g,hu,← List.map_coe_finRange,List.map_map,Function.comp_def,
    choice_first,choice_word]
  apply List.map_congr_left
  intro x hx
  simp only [p,grid,sourceGrid,sourcePartition,sourceLabels,sourceTab,sourceValue]
  rw [fetch_map _ _ _ _ hx]
  rfl

def huskOptions (ws : List Tape) := ws.flatMap fun w => protect w []

theorem husk_options (p : Fin n → Option (Fin n)) (vs : List (Fin n)) (z : Tape) :
    huskOptions (vs.map fun x => (wordBits (p x)).reverse) ++ z = optionStream p vs z := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    simp only [huskOptions,List.map_cons,List.flatMap_cons,optionStream,List.append_assoc,
      protect,List.append_nil] at *
    rw [ih]

def huskPairs (bs us : Tape) :=
  ((List.range bs.length).reverse.flatMap fun i =>
    [true,bs[i]?.getD false,us[i]?.getD false]) ++ [false]

theorem husk_pairs (S U : Finset (Fin n)) :
    huskPairs (packedMask S) (packedMask U) = maskFeed S U := by
  have len : (packedMask S).length = n := by simp [packedMask]
  rw [huskPairs,len,← List.map_coe_finRange,← List.map_reverse,maskFeed,bitPairs]
  generalize (List.finRange n).reverse = vs
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    have h (P : Finset (Fin n)) : (packedMask P)[i.val]?.getD false = maskBit P i := by
      simp [packedMask,List.getElem?_map]
    simp only [List.map_cons,List.flatMap_cons,List.append_assoc,h,ih,framed]
    rfl

#print axioms husk_words
#print axioms husk_options
#print axioms husk_pairs
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
