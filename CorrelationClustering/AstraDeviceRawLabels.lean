import CorrelationClustering.AstraDeviceMarkArray

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rawLabels (p : Fin n → Option (Fin n)) :=
  (optionWords p (List.finRange n)).flatten

theorem raw_length (p : Fin n → Option (Fin n)) :
    (rawLabels p).length = n*labelWidth n := by
  have h (xs : List Tape) : xs.flatten.length = opackSum xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatten_cons,List.length_append,ih,opackSum]
  rw [rawLabels,h,(option_sizes p _).1,List.length_finRange]

theorem mark_labels (p : Fin n → Option (Fin n)) (a t v : Tape) :
    Stops markArray (.start,a,unary (labelWidth n) ++ false::t,(rawLabels p).reverse,v)
      (.done,opackMarked (optionWords p (List.finRange n)) a,t,[],v)
      (arrayTime n (labelWidth n)) := by
  have h := array_run (labelWidth n) (labelWidth_pos n) (optionWords p (List.finRange n)) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [List.length_reverse,wordBits,field_length]) a t v
  rwa [show (optionWords p (List.finRange n)).length = n by simp [optionWords]] at h

theorem array_width (U : Finset (Fin n)) (a t v : Tape) :
    ∃ i ≤ 6*n+3+1+12*(n+2), Stops setWidth (.inl .start,a,protect (packedMask U) t,[],v)
      (.inr .done,a,protect (packedMask U) t,List.replicate (labelWidth n) false,v) i := by
  have h := centre_size (packedMask U) a t [] v
  rw [show (packedMask U).length = n by simp [packedMask]] at h
  obtain ⟨i,hi,g⟩ := halves_correct n a (protect (packedMask U) t) [] v
  rw [List.append_nil] at g
  exact ⟨6*n+3+1+i,by omega,seq_stops (q := halves) (fun _ => .start) h g⟩

#print axioms raw_length
#print axioms mark_labels
#print axioms array_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
