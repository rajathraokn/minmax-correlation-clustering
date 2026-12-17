import CorrelationClustering.AstraDeviceTouchSemantics

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem touch_labels (U hit : Finset (Fin n)) (f : Fitted n (Fin n))
    (p : Fitted n (Option (Fin n))) :
    let xs := List.finRange n
    let rows := touchKeys U hit (sourceValue f.val) (sourceValue p.val) xs
    (bitAnswers rows).map Prod.fst =
      xs.map (sourceValue (retainAttach (List.nodup_finRange n) U hit p f).1.val) := by
  intro xs rows
  let key := touchKey U hit (sourceValue f.val) (sourceValue p.val)
  have size (i) : (key i).length ≤ labelWidth n+1 := by
    dsimp only [key,touchKey,touchWord]
    split <;> simp only [List.length_cons,List.length_reverse,wordBits,field_length,le_refl]
  have h := (split_batch key xs (labelWidth n+1) size).1
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  rw [(retainAttach_spec all (List.nodup_finRange n) U hit p f).1,(labelTable_spec all _).1,
    ← touch_rep]
  exact h

#print axioms touch_labels
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem touch_order (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (xs : List (Fin n)) :
    (touchKeys U hit f p xs).map Prod.fst = xs := by
  simp [touchKeys,Function.comp_def]

#print axioms touch_order
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem touch_time (U hit : Finset (Fin n)) (f : Fin n → Fin n)
    (p : Fin n → Option (Fin n)) (hn : 0 < n) :
    findTime (touchKeys U hit f p (List.finRange n)) ≤ passBudget n := by
  have len (i) : (touchKey U hit f p i).length ≤ splitWidth n 1 := by
    dsimp only [touchKey,touchWord,splitWidth]
    split <;> simp only [List.length_cons,List.length_reverse,wordBits,field_length] <;> omega
  simpa only [Nat.mul_one] using seek_time (touchKey U hit f p) hn 1 (by decide) len

#print axioms touch_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
