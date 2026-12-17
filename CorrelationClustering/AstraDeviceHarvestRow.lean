import CorrelationClustering.AstraDeviceSproutActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem harvest_choice (read : Query (Fin n)) (U T : Finset (Fin n)) (m u : ℕ) (x : Fin n) :
    let get := (meterMatrix (List.finRange n) read).1
    let j := rectTick get U T m u 1 2
    let cs := rectCenters get U T m u 1 2
    let ps := sweepPass get U T m u 1 2
    localChoice n x.val ((j : ℚ)/u) (stretchRows (denseRows read)) (cs.map Fin.val) =
      ((viewPass ps).1 x).map Fin.val := by
  intro get j cs ps
  rw [choice_first]
  simp only [ps,sweep_pass,viewPass,sourceLabels,sourceTab,sourceValue]
  rw [fetch_map _ _ _ _ (List.mem_finRange x)]

def harvestClass (bs : Tape) (f : ℕ → Option ℕ) (x : ℕ) :=
  (List.range bs.length).map fun y => bs[y]?.getD false && decide (f y = f x)

theorem harvest_class (U : Finset (Fin n)) (f : ℕ → Option ℕ) (g : Fin n → Option (Fin n))
    (hf : ∀ i : Fin n, f i.val = (g i).map Fin.val) (x : Fin n) :
    harvestClass (packedMask U) f x.val = packedMask (U.filter fun y => g y = g x) := by
  have len : (packedMask U).length = n := by simp [packedMask]
  rw [harvestClass,len,← List.map_coe_finRange,List.map_map]
  conv => rhs; unfold packedMask
  apply List.map_congr_left
  intro i _
  have h : (packedMask U)[i.val]?.getD false = maskBit U i := by
    simp [packedMask,List.getElem?_map]
  have e : (g i).map Fin.val = (g x).map Fin.val ↔ g i = g x := by
    cases g i <;> cases g x <;> simp [Fin.val_inj]
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp_def,h,hf,e,maskBit_iff]

def harvestRow (bs ts : Tape) (j u : ℕ) (xs : List ℚ) (cs : List ℕ) :=
  let f := fun y => localChoice bs.length y ((j : ℚ)/u) xs cs
  (flagPoints (sweepFlags false ts j u xs cs)).map (harvestClass bs f)

theorem harvest_row (read : Query (Fin n)) (U T : Finset (Fin n)) (m u : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let j := rectTick get U T m u 1 2
    let cs := rectCenters get U T m u 1 2
    let ps := sweepPass get U T m u 1 2
    harvestRow (packedMask U) (packedMask T) j u (stretchRows (denseRows read)) (cs.map Fin.val) =
      (jobs vs U [viewPass ps]).map packedMask := by
  intro vs get j cs ps
  have len : (packedMask U).length = n := by simp [packedMask]
  unfold j cs ps get vs
  simp only [harvestRow,len,sweep_flags,Bool.false_eq_true,if_false,flag_points,distancePoints,
    jobs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map,Function.comp_def,viewPass]
  apply List.map_congr_left
  intro i _
  exact harvest_class U _ _ (harvest_choice read U T m u) i

#print axioms harvest_choice
#print axioms harvest_class
#print axioms harvest_row
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
