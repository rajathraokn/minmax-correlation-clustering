import CorrelationClustering.AstraDeviceDepthFlags

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pivot_point (U : Finset (Fin n)) (c : Fin n) :
    c.val ∈ distancePoints U ↔ c ∈ U := by
  simp [distancePoints,enumerate,Fin.val_inj]

theorem pivot_length (U : Finset (Fin n)) : (distancePoints U).length = U.card := by
  rw [distancePoints,List.length_map]
  exact enumerate_length (fun i => List.mem_finRange i) (List.nodup_finRange n) U

abbrev PivotData := List ℕ × List ℕ

def pivotTerm (c : ℕ) (p : PivotData) :=
  maskFrac (if c ∈ p.1 then 1 else 0) (if c ∈ p.2 then p.1.length else 0) p.2.length

def pivotVote (ps : List PivotData) (c : ℕ) :=
  let a := UnitBox.scoreFold (ps.reverse.map (pivotTerm c))
  decide (a.1 ≤ a.2.1)

abbrev PivotState := List ℕ × List ℕ × List PivotData

def pivotMove (s : PivotState) : PivotState :=
  match s.2.1.find? (pivotVote s.2.2) with
  | none => s
  | some c => (s.1 ++ [c],s.2.1.filter (fun x => x != c),s.2.2.filter (fun p => decide (c ∉ p.2)))

def pivotCycle (k : ℕ) (s : PivotState) :=
  (List.replicate k ()).foldl (fun a _ => pivotMove a) s

def pivotFinish (s : PivotState) := s.1 ++ s.2.1

def pivotOrder (cs : List ℕ) (ps : List PivotData) :=
  pivotFinish (pivotCycle cs.length ([],cs,ps))

def pivotRow (bad outer : Fin n → Finset (Fin n)) (x : Fin n) : PivotData :=
  (distancePoints (bad x),distancePoints (outer x))

def pivotRows (bad outer : Fin n → Finset (Fin n)) (T : Finset (Fin n)) :=
  (enumerate (List.finRange n) T).map (pivotRow bad outer)

theorem pivot_term (bad outer : Fin n → Finset (Fin n)) (x c : Fin n) :
    pivotTerm c.val (pivotRow bad outer x) = scoreFields (Ratio.delta (bad x) (outer x) c) := by
  simp only [pivotTerm,pivotRow,pivot_point,pivot_length,mask_frac,Ratio.delta]

theorem pivot_vote (bad outer : Fin n → Finset (Fin n)) (T : Finset (Fin n)) (c : Fin n) :
    pivotVote (pivotRows bad outer T) c.val =
      (Ratio.center (List.finRange n) bad outer T c).1 := by
  let xs := enumerate (List.finRange n) T
  let terms := xs.map fun x => Ratio.delta (bad x) (outer x) c
  have e : (pivotRows bad outer T).reverse.map (pivotTerm c.val) =
      terms.reverse.map scoreFields := by
    simp only [pivotRows,terms,xs,← List.map_reverse,List.map_map,Function.comp_def,pivot_term]
  unfold pivotVote
  rw [e]
  exact (congrArg judgeBool (score_operands terms)).trans (judge_check terms)

theorem pivot_find (bad outer : Fin n → Finset (Fin n)) (T : Finset (Fin n)) (cs : List (Fin n)) :
    (cs.map Fin.val).find? (pivotVote (pivotRows bad outer T)) =
      (Ratio.scan (Ratio.center (List.finRange n) bad outer T) cs).1.1.map Fin.val := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.find?_cons,pivot_vote,Ratio.scan]
    cases h : (Ratio.center (List.finRange n) bad outer T c).1 <;> simp [h,ih]

theorem pivot_filter (bad outer : Fin n → Finset (Fin n)) (T : Finset (Fin n)) (c : Fin n) :
    (pivotRows bad outer T).filter (fun p => decide (c.val ∉ p.2)) =
      pivotRows bad outer (T.filter fun x => c ∉ outer x) := by
  simp only [pivotRows,List.filter_map,Function.comp_def,pivotRow,pivot_point,enum_filter]

theorem pivot_erase (cs : List (Fin n)) (h : cs.Nodup) (c : Fin n) :
    (cs.map Fin.val).filter (fun x => x != c.val) = (cs.erase c).map Fin.val := by
  rw [h.erase_eq_filter,List.filter_map]
  have e : (fun x : ℕ => x != c.val) ∘ Fin.val = fun x : Fin n => x != c := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [bne_iff_ne,Fin.val_inj]
  rw [e]

#print axioms pivot_point
#print axioms pivot_length
#print axioms pivot_term
#print axioms pivot_vote
#print axioms pivot_find
#print axioms pivot_filter
#print axioms pivot_erase
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
