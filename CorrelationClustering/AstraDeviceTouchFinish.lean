import CorrelationClustering.AstraDeviceTouchRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def finishTouch := seqTable (seqTable preparedTouch keySetup (fun _ => .count))
  finishKeys (fun _ => .inl (.inl (.inl .start)))

theorem touch_finish (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (z : Tape) (hn : 0 < n) :
    let xs := List.finRange n
    let a := bitPairs (maskBit U) (maskBit hit) xs
    let w := touchBuffer f p z
    let rows := touchKeys U hit f p xs
    let ids := (bitAnswers rows).map Prod.fst
    ∃ i ≤ 25*touchBudget n z,
      Stops finishTouch (.inl (.inl (.inl (.inl .start))),[],a,w,[])
        (.inr (.inr .done),[],keyIndex rows [],writtenIds ids z.reverse,[]) i := by
  intro xs a w rows ids
  obtain ⟨i,hi,h⟩ := touch_prepared U hit f p z hn
  have g := seq_stops (q := keySetup) (fun _ => .count) h
    (setup_run n (keyQueries rows []) z)
  obtain ⟨j,hj,b⟩ := finish_keys rows (touch_order U hit f p xs) z
  refine ⟨_,?_,seq_stops (q := finishKeys) (fun _ => .inl (.inl (.inl .start))) g b⟩
  have pos := (touch_budget U hit f p z hn).1
  have cost := (touch_budget U hit f p z hn).2.2.2
  have time : findTime rows ≤ passBudget n := touch_time U hit f p hn
  unfold touchBudget at *
  omega

#print axioms touch_finish
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def returnTouch := seqTable finishTouch reclaim (fun _ => .next)

theorem touch_return (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (z : Tape) (hn : 0 < n)
    (labels : List (Fin n)) (len : labels.length = n)
    (eq : (bitAnswers (touchKeys U hit f p (List.finRange n))).map Prod.fst = labels) :
    let a := bitPairs (maskBit U) (maskBit hit) (List.finRange n)
    let w := touchBuffer f p z
    ∃ i ≤ 230*touchBudget n z,
      Stops returnTouch (.inl (.inl (.inl (.inl (.inl .start)))),[],a,w,[])
        (.inr .done,[],z,[],writtenIds labels []) i := by
  intro a w
  let rows := touchKeys U hit f p (List.finRange n)
  obtain ⟨i,hi,h⟩ := touch_finish U hit f p z hn
  rw [eq] at h
  have matchLen : rows.length = labels.length := by simp [rows,touchKeys,len]
  have g := reclaim_run rows labels z matchLen
  refine ⟨_,?_,seq_stops (q := reclaim) (fun _ => .next) h g⟩
  have peak := (stops_space h h.1).2
  have init : a.length+w.length ≤ touchBudget n z := (touch_budget U hit f p z hn).2.1
  have pos := (touch_budget U hit f p z hn).1
  have cost := reclaim_time rows labels z
  change tapeSize ((),[],keyIndex rows [],writtenIds labels z.reverse,[]) ≤
    tapeSize ((),[],a,w,[])+4*i at peak
  simp only [tapeSize,List.length_nil] at peak cost
  omega

#print axioms touch_return
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
