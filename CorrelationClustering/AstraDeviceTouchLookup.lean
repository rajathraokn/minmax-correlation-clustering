import CorrelationClustering.AstraDeviceBottomHits

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem touch_seen (key : Tape) (rows : List Tape) :
    ((packedSeen key rows).1 = true ↔ key ∈ rows) ∧
    (packedSeen key rows).2 ≤ rows.length*(key.length+1) := by
  induction rows with
  | nil => simp [packedSeen]
  | cons y ys ih =>
    rw [packedSeen,List.length_cons,Nat.succ_mul]
    by_cases h : y = key
    · simp [h]
    · rw [if_neg h,List.mem_cons,or_iff_right (Ne.symm h)]
      exact ⟨ih.1,by dsimp only; omega⟩

#print axioms touch_seen
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def touchWord (f : Fin n → Fin n) (x : Fin n) := (wordBits (some (f x))).reverse
def touchRows (hit : Finset (Fin n)) (f : Fin n → Fin n) :=
  (enumerate (List.finRange n) hit).map (touchWord f)
def touchTable (hit : Finset (Fin n)) (f : Fin n → Fin n) := framed id (touchRows hit f)

theorem touch_lookup (hit : Finset (Fin n)) (f : Fin n → Fin n) (x : Fin n) :
    let key := touchWord f x
    let tbl := touchTable hit f
    ∃ i ≤ 4*(n*(labelWidth n+1))+2,
      Stops lookup (.seek,key,tbl,[],[]) (.halt (maskBit (hit.image f) (f x)),key,tbl,[],[]) i := by
  intro key tbl
  let rows := touchRows hit f
  have len (i) : (touchWord f i).length = labelWidth n := by
    simp only [touchWord,List.length_reverse,wordBits,field_length]
  have width : ∀ y ∈ rows, y.length = key.length := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact (len i).trans (len x).symm
  obtain ⟨i,hi,h⟩ := scan_bound key rows [] [] width
  have l : rows.length ≤ n := by
    unfold rows touchRows
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  obtain ⟨e,b⟩ := touch_seen key rows
  have eq : (packedSeen key rows).1 = maskBit (hit.image f) (f x) := by
    rw [Bool.eq_iff_iff,e,maskBit_iff]
    simp [rows,touchRows,enumerate,key,touchWord,wordBits_eq,Finset.mem_image]
  rw [eq,List.append_nil] at h
  refine ⟨i,?_,h⟩
  rw [show key.length = labelWidth n from len x] at b
  have cap := b.trans (Nat.mul_le_mul_right _ l)
  simp only [List.length_nil] at hi
  omega

#print axioms touch_lookup
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
