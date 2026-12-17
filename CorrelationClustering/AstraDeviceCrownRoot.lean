import CorrelationClustering.AstraDeviceArborRoot

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem crown_keys (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let vs := List.finRange n
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    let U := grid.1.2
    let ps := grid.2
    let ds := layerSets vs get S m u L k M
    (packedDistinct (sourceJobs vs U ps).1).1 = ds ∧
      ds = requests vs U (ps.map viewPass) ∧ ds.length ≤ n := by
  intro vs grid U ps ds
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  obtain ⟨eq,_,jl,_⟩ := retainJobs_spec all (List.nodup_finRange n) get S m u L k M
  have size : (sourceJobs vs U ps).1.length ≤ vs.length := (congrArg List.length eq).le.trans jl
  have e : ds = (distinctCount (jobs vs U (ps.map viewPass))).1 := by
    unfold ds layerSets
    rw [← sourceGrid_spec]
    rfl
  rw [e,(packedDistinct_spec all _ size).1,eq,(distinct_spec _).1]
  exact ⟨rfl,rfl,(List.dedup_sublist _).length_le.trans (jl.trans (by simp [vs]))⟩

theorem crown_light (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs w).1
    let ds := layerSets vs get S (count K Z).1 (scaleWord k Z).1.1 L k M
    cullMasks k K Z L (min M n) (packedMask S) (stretchRows (denseRows w)) =
      ds.map packedMask := by
  intro vs get ds
  rw [cull_grid,(crown_keys get S _ _ L k M).1]

set_option maxHeartbeats 1500000 in
theorem crown_cache (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (child : Finset (Fin n) → Result (Fin n))
    (len : (requests (List.finRange n) U ps).length ≤ n) :
    (runJobs (List.finRange n) U ps child).1 = codes U (fun P => (child P).1) ps := by
  let vs := List.finRange n
  let sets := requests vs U ps
  let tab := sets.map (fun P => (P,child P))
  let read := fun P => ((lookupCount (id,0) P tab).1.1,(lookupCount (id,0) P tab).2)
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have h (P) : (read P).2 ≤ vs.length :=
    (lookupCount_spec (id,0) P tab).2.trans (by
      simp only [tab,List.length_map,vs,List.length_finRange]
      exact len)
  change (runJobs vs U ps child).1 = codes U (fun P => (child P).1) ps
  simp only [runJobs,(distinct_spec (jobs vs U ps)).1]
  refine (codeTable_spec all U ps read h).1.trans (codes_ext all U ps ?_)
  intro P hp
  have e : fetch (id,0) P tab = child P := fetch_map (id,0) child sets P hp
  exact (congrArg Prod.fst (lookupCount_spec (id,0) P tab).1).trans (congrArg Prod.fst e)

theorem crown_mask (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let vs := List.finRange n
    let grid := (sourceGrid vs get S m u L k M).1.1.1
    let ds := layerSets vs get S m u L k M
    let rows := twigRows ds (fun P => (child P).1)
    twigMask (packedMask grid.1.2) (twigTags grid.1.2 (grid.2.map viewPass)) rows =
      packedMask (layerHeavy vs get S m u L k M child).1 := by
  intro vs grid ds rows
  obtain ⟨_,eq,len⟩ := crown_keys get S m u L k M
  rw [eq] at len
  unfold rows ds
  rw [eq,twig_mask,(heavyScan_spec (fun i => List.mem_finRange i) _ _ _).1]
  unfold layerHeavy
  rw [← sourceGrid_spec]
  simp only [viewWork,viewPass]
  apply congrArg packedMask
  ext i
  rw [Finset.mem_filter,Finset.mem_filter,crown_cache _ _ _ len]

def crownRows (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :=
  let vs := List.finRange n
  let get := (meterMatrix vs w).1
  let ds := layerSets vs get S (count K Z).1 (scaleWord k Z).1.1 L k M
  twigRows ds (fun P => (child P).1)

theorem crown_heavy (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let vs := List.finRange n
    let get := (meterMatrix vs w).1
    let h := layerHeavy vs get S (count K Z).1 (scaleWord k Z).1.1 L k M child
    let pass := budPass k K Z L (min M n) (packedMask S) (stretchRows (denseRows w))
    let rows := crownRows w S k K Z L M child
    twigMask pass.1 pass.2 rows = packedMask h.1 := by
  intro vs get h pass rows
  unfold pass
  rw [bud_grid]
  exact crown_mask get S _ _ L k M child

theorem crown_zip (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let rows := crownRows w S k K Z L M child
    let ms := cullMasks k K Z L (min M n) (packedMask S) (stretchRows (denseRows w))
    ms.zip (rows.map Prod.snd) = rows := by
  intro rows ms
  have h : rows.map Prod.fst = ms := by
    unfold ms
    rw [crown_light]
    simp only [rows,crownRows,twigRows,List.map_map,Function.comp_def]
  rw [← h,bud_zip]

theorem crown_count (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let vs := List.finRange n
    let get := (meterMatrix vs w).1
    let u := (scaleWord k Z).1.1
    let h := layerHeavy vs get S (count K Z).1 u L k M child
    let l := (enumerate vs h.2).toFinset.card
    limbCount u (packedMask h.1) (denseRows w) = l ∧ l = h.2.card := by
  intro vs get u h l
  have eq : l = h.2.card := congrArg Finset.card (enum_eq (fun i => List.mem_finRange i) _)
  exact ⟨(limb_count w h.1 u).trans eq.symm,eq⟩

def crownLabels (ds : List (Finset (Fin n))) (child : Finset (Fin n) → Result (Fin n)) :=
  ds.map fun P => (List.finRange n).map (fun i => ((child P).1 i).val)

theorem crown_labels (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let vs := List.finRange n
    let get := (meterMatrix vs w).1
    let ds := layerSets vs get S (count K Z).1 (scaleWord k Z).1.1 L k M
    (crownRows w S k K Z L M child).map Prod.snd = crownLabels ds child := by
  simp only [crownRows,twigRows,List.map_map,Function.comp_def,crownLabels]

theorem crown_power (Z s : ℕ) : (Z^s).bits.length ≤ Z.size * s + 1 := by
  have le : Z^s ≤ 2^(Z.size*s) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.size_le.mp (le_refl Z.size)).le _
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
  have pos : 0 < 2^(Z.size*s) := by positivity
  omega

theorem crown_threshold (n B Z s : ℕ) :
    stemTally n B (Z^s) = min (thresholdWord B Z s).1 n := by
  rw [stemTally,stem_range,thresholdWord_eq,threshold,pow_two]

def crownAction (h : Finset (Fin n) × Finset (Fin n)) (u : ℕ) : List (ArborOp n) :=
  if 1 < h.2.card then [some (some (h.1,u,(enumerate (List.finRange n) h.2).toFinset.card))] else []

theorem crown_action (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ)
    (child : Finset (Fin n) → Result (Fin n)) :
    let vs := List.finRange n
    let get := (meterMatrix vs w).1
    let u := (scaleWord k Z).1.1
    let h := layerHeavy vs get S (count K Z).1 u L k M child
    let l := limbCount u (packedMask h.1) (denseRows w)
    crownAction h u = if 2 ≤ l then [some (some (h.1,u,l))] else [] := by
  intro vs get u h l
  obtain ⟨eq,hc⟩ := crown_count w S k K Z L M child
  have e : l = h.2.card := eq.trans hc
  rw [crownAction,e,hc]
  split <;> split <;> first | rfl | omega

def crownChildren (w : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :=
  layerSets (List.finRange n) (meterMatrix (List.finRange n) w).1 S
    (count K Z).1 (scaleWord k Z).1.1 L k M

theorem crown_layer (B k s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (a : Sap n) :
    let vs := List.finRange n
    let get := (meterMatrix vs a.dst).1
    let p := (scaleWord k Z).1
    let L := p.2.1
    let M := (thresholdWord B Z s).1
    let child := fun P => indexedExecute vs B k s P L L a.dst
    let h := layerHeavy vs get S (count K Z).1 p.1 L k M child
    let ds := crownChildren a.dst S k K Z L M
    let lead := some a.via :: (ds.map (fun P => arborTree B k s P L L (sapSame a.dst))).flatten
    ∃ tail, arborTree B k (s+1) S K Z a = lead ++ crownAction h p.1 ++ tail := by
  intro vs get p L M child h ds lead
  rw [arborTree]
  by_cases hh : 1 < h.2.card
  · rw [crownAction,if_pos hh,if_pos hh]
    cases s <;> rw [arborTree] <;> simp only [lead,ds,crownChildren,List.cons_append,
      List.append_assoc,List.singleton_append,List.nil_append] <;> exact ⟨_,rfl⟩
  · rw [crownAction,if_neg hh,if_neg hh]
    exact ⟨[none],rfl⟩

#print axioms crown_keys
#print axioms crown_light
#print axioms crown_cache
#print axioms crown_mask
#print axioms crown_heavy
#print axioms crown_zip
#print axioms crown_count
#print axioms crown_labels
#print axioms crown_power
#print axioms crown_threshold
#print axioms crown_action
#print axioms crown_layer
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
