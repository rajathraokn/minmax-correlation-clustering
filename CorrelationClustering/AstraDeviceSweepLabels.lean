import CorrelationClustering.AstraDeviceRectSet

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sweepPass (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (m u p q : ℕ) :=
  let xs := List.finRange n
  (sourcePartition xs get (enumerate xs U) T m u p q).1.1.1

def sweepGood (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (m u p q : ℕ) :=
  let j := rectTick get U T m u p q
  let cs := rectCenters get U T m u p q
  let w := indexedWindow (List.finRange n) get U j u
  T.filter fun x => fails (w.1.1 x) (w.1.2 x) cs = 0

theorem sweep_pass (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (m u p q : ℕ) :
    sweepPass get U T m u p q =
      ((sourceLabels (List.finRange n) get (rectCenters get U T m u p q)
        (rectTick get U T m u p q) u).1,sweepGood get U T m u p q) := by
  have eq : (enumerate (List.finRange n) U).toFinset = U := enum_eq (fun i => List.mem_finRange i) _
  simp only [sweepPass,sourcePartition,eq,sweepGood,rectCenters,rectTick]

def sweepFlags (keep : Bool) (ts : Tape) (j u : ℕ) (xs : List ℚ) (cs : List ℕ) :=
  (List.range ts.length).map fun x =>
    ts[x]?.getD false && (localGate ts.length x j u xs cs == keep)

theorem sweep_flags (read : Query (Fin n)) (U T : Finset (Fin n)) (m u p q : ℕ) (keep : Bool) :
    let get := (meterMatrix (List.finRange n) read).1
    let j := rectTick get U T m u p q
    let cs := rectCenters get U T m u p q
    let good := (sweepPass get U T m u p q).2
    sweepFlags keep (packedMask T) j u (stretchRows (denseRows read)) (cs.map Fin.val) =
      packedMask (if keep then T \ good else good) := by
  intro get j cs good
  have len : (packedMask T).length = n := by simp [packedMask]
  rw [sweepFlags,len,← List.map_coe_finRange,List.map_map]
  conv => rhs; unfold packedMask
  apply List.map_congr_left
  intro i _
  have h : (packedMask T)[i.val]?.getD false = maskBit T i := by
    simp [packedMask,List.getElem?_map]
  have hc : cs.toFinset = U := rect_set get U T m u p q
  dsimp only [Function.comp_def]
  rw [h,gate_ring read U i j u cs hc]
  apply Bool.eq_iff_iff.mpr
  cases keep <;> simp [good,sweep_pass,sweepGood,maskBit_iff,ring_hit,Bool.eq_false_iff,
    cs,j,get]
  tauto

def sweepLabels (n j u : ℕ) (xs : List ℚ) (cs : List ℕ) :=
  (List.range n).map fun x =>
    paddedId n x ++ (choiceWord n (localChoice n x ((j : ℚ)/u) xs cs)).reverse

theorem sweep_labels (read : Query (Fin n)) (U T : Finset (Fin n)) (m u p q : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let j := rectTick get U T m u p q
    let cs := rectCenters get U T m u p q
    let ps := sweepPass get U T m u p q
    sweepLabels n j u (stretchRows (denseRows read)) (cs.map Fin.val) =
      ps.1.val.rows.map (wireRow id) := by
  intro get j cs ps
  simp only [sweepLabels,← List.map_coe_finRange,List.map_map,Function.comp_def,
    bridge_id,choice_first,choice_word,List.reverse_reverse,ps,sweep_pass,sourceLabels,sourceTab]
  rfl

#print axioms sweep_pass
#print axioms sweep_flags
#print axioms sweep_labels
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
