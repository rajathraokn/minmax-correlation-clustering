import CorrelationClustering.AstraDeviceHandoffRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History UnitBox
variable {n : ℕ}

theorem exact_inject : Function.Injective UnitBox.wireRow := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [UnitBox.wireRow,UnitBox.wireRow,List.cons.injEq] at h
      have e := congrArg UnitBox.wireSplit h.2
      rw [UnitBox.wire_split,UnitBox.wire_split,Prod.mk.injEq] at e
      have xy := congrArg readRatWord e.1
      rw [wire_rat,wire_rat] at xy
      rw [xy,ih e.2]

def exactRow (n i : ℕ) (xs : List ℚ) :=
  UnitBox.wireRow (((List.range n).map (rootSlot n i)).map
    fun j => ((0:ℚ)::1::xs)[j]?.getD 0)

def exactKey (w : Col (Fin n) → ℚ) (i : Fin n) :=
  (List.finRange n).map (distance w i)

theorem exact_row (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ) (i : Fin n) :
    exactRow n i.val (List.ofFn x) =
      UnitBox.wireRow (exactKey (pointTable (List.finRange n) r x) i) := by
  rw [exactRow,← List.map_coe_finRange,List.map_map,List.map_map,exactKey]
  apply congrArg UnitBox.wireRow
  apply List.map_congr_left
  intro j _
  change slotValue x (squareIndex n i.val j.val+2) = _
  rw [slot_shift,← offset_index r,← point_address]
  rfl

theorem exact_same (d : Fin n → Fin n → ℚ) (i j : Fin n) (xs : List (Fin n)) :
    (sameRow d i j xs).1 = decide (xs.map (d i) = xs.map (d j)) := by
  induction xs with
  | nil => simp [sameRow]
  | cons x xs ih =>
    rw [sameRow]
    by_cases h : d i x = d j x <;> simp [same_eq,h,ih]

theorem exact_first (w : Col (Fin n) → ℚ) (i : Fin n) (xs : List (Fin n)) :
    (Mix.first (List.finRange n) (distance w) i xs).1 =
      (xs.find? (fun j => decide (exactKey w j = exactKey w i))).getD i := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [Mix.first,List.find?_cons]
    simp only [exact_same,exactKey] at *
    cases decide ((List.finRange n).map (distance w j) = (List.finRange n).map (distance w i))
    · exact ih
    · rfl

theorem exact_zero (w : Query (Fin n)) :
    (Mix.zero (List.finRange n) w).1 = zeroLabels (List.finRange n) (values w) := by
  let vs := List.finRange n
  let f := fun i => Mix.first vs (distance (values w)) i vs
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  simp only [Mix.zero,readMatrix_eq (fun i => List.mem_finRange i)]
  funext i
  exact (congrArg Prod.fst (fetch_map (i,0) f vs i (all i))).trans
    (exact_first (values w) i vs)

def exactTable (n : ℕ) (xs : List ℚ) :=
  (List.range n).map fun i => (exactRow n i xs,true :: i.bits)

def exactMatch (rows : List (Tape × Tape)) (key : Tape) :=
  ((rows.find? (fun p => decide (key = p.1))).map Prod.snd).getD []

theorem exact_find (w : Col (Fin n) → ℚ) (i : Fin n) :
    let entry := fun j : Fin n => (UnitBox.wireRow (exactKey w j),true :: j.val.bits)
    exactMatch ((List.finRange n).map entry) (UnitBox.wireRow (exactKey w i)) =
      true :: (zeroLabels (List.finRange n) w i).val.bits := by
  intro entry
  have test (j : Fin n) : decide (UnitBox.wireRow (exactKey w i) = (entry j).1) =
      decide (exactKey w j = exactKey w i) := by
    apply decide_eq_decide.mpr
    exact exact_inject.eq_iff.trans eq_comm
  have hit : ((List.finRange n).find? fun j => decide (exactKey w j = exactKey w i)).isSome :=
    List.find?_isSome.mpr ⟨i,List.mem_finRange i,by simp⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hit
  change _ = true :: (((List.finRange n).find?
    (fun j => decide (exactKey w j = exactKey w i))).getD i).val.bits
  simp only [exactMatch,List.find?_map,Function.comp_def,test,hj,Option.map_some,Option.getD_some]
  rfl

def exactIds (n : ℕ) (xs : List ℚ) :=
  let rows := exactTable n xs
  stateWords (rows.map fun p => exactMatch rows p.1)

theorem exact_labels (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ) :
    let w := pointTable (List.finRange n) r x
    exactIds n (List.ofFn x) = stateIds (barkVec (zeroLabels (List.finRange n) w)) := by
  intro w
  let entry := fun j : Fin n => (UnitBox.wireRow (exactKey w j),true :: j.val.bits)
  have e : exactTable n (List.ofFn x) = (List.finRange n).map entry := by
    simp only [exactTable,← List.map_coe_finRange,List.map_map,Function.comp_def,exact_row,entry,w]
  rw [exactIds,e,stateIds,barkVec,List.map_map,List.map_map]
  apply congrArg stateWords
  apply List.map_congr_left
  intro i _
  exact exact_find w i

theorem exact_halt (G : SignedGraph (Fin n)) (r : ℕ) (hn : 0 < n)
    (a : Offer n r) (ha : handoffOffer G r = some a) (hb : a.B = 0)
    (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (e : values a.read = pointTable (List.finRange n) r x) :
    clockInput G r = handoffFrame n r (true :: true :: true :: exactIds n (List.ofFn x)) := by
  rw [exact_labels,← e,← exact_zero]
  apply handoff_stop
  rw [handoff_start,ha,Option.map_some,Option.getD_some,handoffStart,if_neg (by omega),if_pos hb]

theorem exact_point (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n)
    (a : Offer n r) (ha : handoffOffer G r = some a) :
    sapWire r a.read ≤ (binaryWork G r)^2 := by
  have ok := (canopy_search (reload G r).1 r (reload_aligned G r) n le_rfl a ha).2
  exact sap_wire G r hn a.read (canopy_mono ok (Nat.le_mul_of_pos_left _
    (Nat.pow_pos (by unfold canopyStep; positivity))))

theorem exact_reply (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n)
    (out : Tape) (run : WireResult (graphKeys (List.finRange n) G.pos G.neg r n) [] out) :
    (handoffInput n out).length ≤ 12*(binaryWork G r)^2 := by
  have le := (sap_room G r hn).1
  rcases handoff_reply G r [] out run with ⟨rfl,_⟩ | ⟨a,x,rfl,h,b,_,chart⟩
  · simp only [handoffInput,state_pair,clockBase,List.length_replicate,List.length_nil]
    omega
  have cap := exact_point G r hn a h
  rw [sapWire,chart] at cap
  have len : a.B.bits.length ≤ n := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans b
  simp only [handoffInput,pointWord,state_pair,clockBase,List.length_replicate,List.length_nil,
    List.length_cons]
  omega

theorem exact_cap (G : SignedGraph (Fin n)) (r : ℕ) (hn : 2 ≤ n)
    (out : Tape) (run : WireResult (graphKeys (List.finRange n) G.pos G.neg r n) [] out)
    (i : ℕ) (hi : i ≤ r) :
    (handoffInput n out).length + 4*i + 1 ≤ clockCap n r := by
  have h := exact_reply G r hn out run
  have a := (sap_room G r hn).1
  have b := (sap_room G r hn).2.1
  have bound : (binaryWork G r)^2 ≤ ((n+524288)^clockStages r)^14 := by
    apply (Nat.pow_le_pow_left (binaryWork_le G r) 2).trans
    exact Nat.pow_le_pow_right (by positivity) (by decide)
  unfold clockCap
  omega

#print axioms exact_inject
#print axioms exact_row
#print axioms exact_same
#print axioms exact_first
#print axioms exact_zero
#print axioms exact_find
#print axioms exact_labels
#print axioms exact_halt
#print axioms exact_point
#print axioms exact_reply
#print axioms exact_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
