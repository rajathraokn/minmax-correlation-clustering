import CorrelationClustering.AstraDeviceMaskGrid
import CorrelationClustering.AstraDeviceGatherGraph

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def distanceCuts (m u i : ℕ) (xs : List ℚ) : MaskPair :=
  let a := 2*((m : ℚ)+i)
  (xs.map (fun x => decide (x ≤ a/u)),xs.map (fun x => decide (x ≤ (a+2)/u)))

def distanceMasks (m u : ℕ) (rows : List (List ℚ)) :=
  (List.range m).map fun i => rows.map (distanceCuts m u i)

theorem distance_cuts (m u i : ℕ) :
    let z := (neighbors (midpoint m i).1).1
    (z.1 : ℚ)/u = 2*((m : ℚ)+i)/u ∧ (z.2 : ℚ)/u = (2*((m : ℚ)+i)+2)/u := by
  simp only [midpoint_spec,(neighbors_spec _).1]
  push_cast
  constructor <;> congr 1 <;> ring

def distanceRows (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) :=
  let pts := enumerate (List.finRange n) S
  pts.map fun x => pts.map fun y => (get y x).1

theorem distance_row (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u i : ℕ) :
    (distanceRows get S).map (distanceCuts m u i) =
      maskTests (List.finRange n) get S u (midpoint m i).1 := by
  obtain ⟨a,b⟩ := distance_cuts m u i
  simp only [distanceRows,distanceCuts,maskTests,scoreMask,List.map_map,Function.comp_def,
    test_eq,a,b]

theorem distance_masks (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u : ℕ) :
    distanceMasks m u (distanceRows get S) = maskGrid get S m u := by
  have e : (enumerate (List.finRange n) S).toFinset = S := enum_eq (fun i => List.mem_finRange i) _
  simp only [distanceMasks,maskGrid,e,ticks,List.map_map,Function.comp_def,distance_row]

def distanceIndex (r : ℕ) (y x : Fin n) :=
  UnitBox.colAddress (List.finRange n) r ([],y,x,y,x)

def distanceKeys (r : ℕ) (S : Finset (Fin n)) :=
  let pts := enumerate (List.finRange n) S
  pts.map fun x => pts.map fun y => distanceIndex r y x

theorem distance_read (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (x y : Fin n) :
    (List.ofFn v)[distanceIndex r y x]?.getD 0 =
      ((meterMatrix (List.finRange n) (slotQuery r v fee)).1 y x).1 := by
  exact slot_distance r v fee y x

def distanceOutput (k m u : ℕ) (js : List (List ℕ)) (xs : List ℚ) :=
  let rows := js.map fun row => row.map fun j => xs[j]?.getD 0
  maskOutput (k,m,distanceMasks m u rows)

theorem distance_result (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (m u k : ℕ) (z : Tape) :
    let get := (meterMatrix (List.finRange n) (slotQuery r v fee)).1
    distanceOutput k m u (distanceKeys r S) (List.ofFn v) ++ false::z =
      unfoldFeed ((scoreJobs get S m u k).map UnitBox.scoreFold) z := by
  intro get
  have h := mask_output get S m u k z
  rw [← distance_masks] at h
  simp only [distanceOutput,distanceKeys,List.map_map,Function.comp_def,distance_read r v fee]
  exact h

theorem distance_bound (r : ℕ) (S : Finset (Fin n)) :
    let js := distanceKeys r S
    js.length ≤ n ∧ ∀ row ∈ js, row.length ≤ n ∧
      ∀ a ∈ row, a < (boxCols (List.finRange n) r).length := by
  intro js
  have le : (enumerate (List.finRange n) S).length ≤ n :=
    (List.length_filter_le _ _).trans_eq List.length_finRange
  constructor
  · simpa only [js,distanceKeys,List.length_map] using le
  · intro row hr
    unfold js distanceKeys at hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨by simpa only [List.length_map] using le,?_⟩
    intro a ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.lt_of_add_lt_add_right (slot_bound r y x)

theorem distance_graph (G : SignedGraph (Fin n)) (r : ℕ) (t w : Tape)
    (run : UnitBox.WireResult (UnitBox.graphKeys (List.finRange n) G.pos G.neg r n) t w) :
    let vs := List.finRange n
    (w = UnitBox.wirePair [] t ∧ cluster G r = id) ∨
    ∃ B ≤ n, ∃ v : Fin (boxCols vs r).length → ℚ,
      w = UnitBox.wirePair (UnitBox.pointWord B v) t ∧
      roundArray vs (UnitBox.pointTable vs r v) B r = cluster G r ∧
      ∀ (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (m u k : ℕ) (z : Tape),
      let get := (meterMatrix vs (slotQuery r v fee)).1
      distanceOutput k m u (distanceKeys r S) (List.ofFn v) ++ false::z =
        unfoldFeed ((scoreJobs get S m u k).map UnitBox.scoreFold) z := by
  intro vs
  rcases gather_graph G r t w run with h | ⟨B,hB,v,hw,eq,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨B,hB,v,hw,eq,distance_result r v⟩

#print axioms distance_cuts
#print axioms distance_row
#print axioms distance_masks
#print axioms distance_read
#print axioms distance_result
#print axioms distance_bound
#print axioms distance_graph
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
