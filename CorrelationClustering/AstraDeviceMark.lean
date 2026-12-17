import CorrelationClustering.AstraDeviceRecordGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def markBits (x : MarkKey n) := wordBits x.1 ++ wordBits (some x.2)

theorem mark_bits (x y : MarkKey n) : markBits x = markBits y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨eq,tail⟩ := field_prefix (labelWidth n) _ _ (code_lt x.1) (code_lt y.1)
      (wordBits (some x.2)) (wordBits (some y.2)) h
    apply Prod.ext
    · simpa only [decode_code] using congrArg (labelDecode n) eq
    · exact (wordBits_eq _ _).mp tail
  · rintro rfl
    rfl

#print axioms mark_bits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem mark_seen (x : MarkKey n) (xs : List (MarkKey n)) :
    let a := packedSeen (markBits x) (xs.map markBits)
    (a.1 = true ↔ x ∈ xs) ∧ a.2 ≤ xs.length*(2*labelWidth n+1) := by
  have len : (markBits x).length = 2*labelWidth n := by
    simp [markBits,wordBits,field_length,two_mul]
  induction xs with
  | nil => simp [packedSeen]
  | cons y ys ih =>
    simp only [List.map_cons,packedSeen,len,mark_bits,List.mem_cons,List.length_cons,
      Nat.succ_mul ys.length]
    split
    · next e => subst y; simp
    · next e =>
      simp only [ih.1,Ne.symm e,false_or]
      exact ⟨trivial,by omega⟩

#print axioms mark_seen
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def markRows (S : Finset (Fin n)) (f : Fitted n (MarkKey n)) :=
  (enumerate (List.finRange n) S).map (sourceValue f.val)

def markTape (S : Finset (Fin n)) (f : Fitted n (MarkKey n)) :=
  framed id ((markRows S f).map markBits)

def cellCap (n : ℕ) := 4*(n*(2*labelWidth n+1))+2

/-- On preassembled mark words, test active membership, leave the
key and table in place and use the halt state as the option tag. -/
theorem mark_cell (S : Finset (Fin n)) (f : Fitted n (MarkKey n)) (v : Fin n) :
    let xs := List.finRange n
    let x := sourceValue f.val v
    let t := markTape S f
    ∃ k ≤ cellCap n, ∃ flag, Stops lookup (.seek,markBits x,t,[],[])
      (.halt flag,markBits x,t,[],[]) k ∧
        (if flag then some x else none) = (retainCell xs S f v).1 := by
  intro xs x t
  let ys := markRows S f
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  have mem : x ∈ ys ↔ ∃ c ∈ S, sourceValue f.val c = x := by
    have e (i : Fin n) : i ∈ enumerate xs S ↔ i ∈ S := by
      rw [← List.mem_toFinset,enum_eq all]
    change x ∈ (enumerate xs S).map (sourceValue f.val) ↔ _
    simp only [List.mem_map,e]
  have len : ys.length ≤ n := by
    unfold ys markRows
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans List.length_finRange.le
  have width : ∀ y ∈ ys.map markBits, y.length = (markBits x).length := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    simp [markBits,wordBits,field_length]
  obtain ⟨k,b,h⟩ := scan_bound (markBits x) (ys.map markBits) [] [] width
  obtain ⟨hit,cap⟩ := mark_seen x ys
  simp only [List.append_nil,List.reverse_nil,List.nil_append] at h
  refine ⟨k,b.trans ?_,_,h,?_⟩
  · unfold cellCap
    simp only [List.length_nil,Nat.add_zero]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 (cap.trans (Nat.mul_le_mul_right _ len))) _
  · rw [(retainCell_spec all S f v).1]
    exact if_congr (hit.trans mem) rfl rfl

#print axioms mark_cell
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
