import CorrelationClustering.AstraDeviceFinishKeys

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def splitMachine (r : Bool) :=
  seqTable (prepareKeys r) finishKeys (fun _ => Sum.inl (Sum.inl (Sum.inl CountPC.start)))

/-- The nonrecursive branch needs no label tape. In the recursive
case every label is consumed, including entries at nonblank vertices. -/
theorem split_machine (r : Bool) (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (g : Fin n → Fin n) (ps : List (Pass (Fin n))) (len : ∀ i, (f i).length = (blank ps).length)
    (z : Tape) :
    let rows := splitRows r f (blank ps) g
    ∃ k ≤ keyTime r f z+1+(findTime rows+z.length+2),
      Stops (splitMachine r)
        (.inl (.inl (.inl (.inl .start))),decisionOut Q H U f (blank ps) z (returned r g (List.finRange n) []))
        (.inr (.inr .done),[],keyIndex rows [],writtenIds ((bitAnswers rows).map Prod.fst) z.reverse,[]) k := by
  intro rows
  have ord : rows.map Prod.fst = List.finRange n := by simp [rows,splitRows,Function.comp_def]
  obtain ⟨i,hi,h⟩ := finish_keys rows ord z
  exact ⟨keyTime r f z+1+i,Nat.add_le_add (le_refl _) hi,
    seq_stops (q := finishKeys) (fun _ => Sum.inl (Sum.inl (Sum.inl CountPC.start)))
      (prepare_keys r Q H U f g ps len z) h⟩

#print axioms split_machine
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
