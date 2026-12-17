import CorrelationClustering.AstraDeviceHitInputs

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def hitStage := seqTable (seqTable hitRestore unpackTable (fun _ => .start))
  scaleTable (fun _ => .pad 9)

theorem hit_stage (read : Query (Fin n)) (Z k : ℕ) (z v : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    let u := (scaleWord k Z).1.1
    ∃ i ≤ stageTime read Z+z.length+v.length,
      Stops hitStage (.inl (.inl .labels),[],savedTapes read Z z,[],v)
        (.inr .done,matrixData get [],unary (4*u) ++ [false],z.reverse ++ v.reverse,[]) i := by
  intro get u
  let w := z.reverse ++ v.reverse
  have a := seq_stops (q := unpackTable) (fun _ => .start) (hit_inputs read Z z v)
    (stored_run read [] (scaleTape Z) w)
  have b := seq_stops (q := scaleTable) (fun _ => .pad 9) a
    (hit_scale Z k (matrixData get []) w)
  refine ⟨_,?_,b⟩
  have cap := hit_scale_time Z
  unfold stageTime hitRestoreTime
  omega

#print axioms hit_stage
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def hitCompare := seqTable hitStage strictTable (fun _ => .inl .start)

/-- Regenerate the strict comparison matrix from the exact tapes
returned by a completed split, including an arbitrary caller suffix. -/
theorem hit_compare (read : Query (Fin n)) (Z k : ℕ) (z v : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    let u := (scaleWord k Z).1.1
    ∃ i ≤ stageTime read Z+z.length+v.length+1+4*matrixCost get u,
      Stops hitCompare (.inl (.inl (.inl .labels)),[],savedTapes read Z z,[],v)
        (.inr (.inr .done),hitBits get u,[],z.reverse ++ v.reverse,[]) i := by
  intro get u
  obtain ⟨i,hi,h⟩ := hit_stage read Z k z v
  obtain ⟨j,hj,g⟩ := strict_matrix get u [] [] (z.reverse ++ v.reverse) []
  rw [List.append_nil] at g
  exact ⟨_,Nat.add_le_add (Nat.add_le_add_right hi 1) hj,
    seq_stops (q := strictTable) (fun _ => .inl .start) h g⟩

#print axioms hit_compare
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
