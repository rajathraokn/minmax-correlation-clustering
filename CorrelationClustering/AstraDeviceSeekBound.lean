import CorrelationClustering.AstraDeviceSeekCost

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem seek_time (key : Fin n → Tape) (hn : 0 < n) (k : ℕ) (pos : 0 < k)
    (len : ∀ v, (key v).length ≤ splitWidth n k) :
    findTime ((List.finRange n).map fun i => (i,key i)) ≤ passBudget n*k := by
  let rows := (List.finRange n).map fun i => (i,key i)
  have size : rows.length = n := by simp [rows]
  have z := zip_cap rows (splitWidth n k) (by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact len i)
  have s := (split_batch key (List.finRange n) (splitWidth n k) len).2
  rw [List.length_finRange] at s
  rw [size] at z
  change findTime rows ≤ _
  rw [findTime,indexTime,size]
  apply le_trans _ (seek_cap hn k pos)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left z _) _) _) _)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 6 s) _) _)

#print axioms seek_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def Found (rows : BitRows n) (labels : List (Fin n)) (budget : ℕ) :=
  ∀ t : Tape, ∃ i ≤ budget,
    Stops findLabels (.inl (.inl .start),unary n,keyQueries rows t,wordBits (n := n) none,[])
      (.inr .done,[],keyIndex rows t,writtenIds labels [],[]) i ∧
    ∀ j d, drive findLabels j (.inl (.inl .start),unary n,keyQueries rows t,
      wordBits (n := n) none,[]) = some d → j ≤ i ∧ tapeSize d ≤ 5*budget+t.length

theorem seek_bound (rows : BitRows n) (labels : List (Fin n)) (budget : ℕ)
    (order : rows.map Prod.fst = List.finRange n)
    (ans : (bitAnswers rows).map Prod.fst = labels) (cap : findTime rows ≤ budget) :
    Found rows labels budget := by
  intro t
  obtain ⟨i,hi,r⟩ := seek_all rows order t
  rw [ans] at r
  refine ⟨i,hi.trans cap,r,fun j d g => ?_⟩
  obtain ⟨le,size⟩ := stops_space r g
  have q := seek_space rows t
  simp only [tapeSize,show (unary n).length = n by simp [unary],wordBits,
    field_length,List.length_nil] at size
  unfold findTime indexTime at hi cap
  exact ⟨le,by unfold tapeSize; omega⟩

#print axioms seek_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
