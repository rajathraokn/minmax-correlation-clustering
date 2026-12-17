import CorrelationClustering.AstraDeviceChildSeek

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Closed rows contain every vertex, so the encoded default is immaterial. -/
theorem child_fetch (s : Fitted n (Fin n)) (c a : Fin n) :
    (fetch (a,0) c (closedRows s)).1 = sourceValue s.val c := by
  unfold closedRows sourceValue
  generalize s.val.rows = rows
  induction rows with
  | nil =>
    simp only [List.nil_append,fetch]
    exact congrArg Prod.fst (fetch_map (a,0) (fun i => (s.val.fallback i,0)) _ _ (List.mem_finRange c))
  | cons p rows ih =>
    obtain ⟨i,v⟩ := p
    by_cases hit : i = c <;> simp [fetch,hit,ih]

#print axioms child_fetch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- A child block is independent of the current centre. -/
def childData (s : Fitted n (Fin n)) : Tape :=
  if h : 0 < n then rowInput some ⟨0,h⟩ (closedRows s) [] else []

theorem child_data (s : Fitted n (Fin n)) :
    (childData s).length ≤ packedWidth n + labelWidth n := by
  unfold childData
  split
  · simp only [rowInput,List.length_append,wire_length,wordBits,field_length,List.length_nil,
      Nat.add_zero]
    exact Nat.add_le_add_right (closedRows_bound s).2 _
  · simp

#print axioms child_data
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def childSelect (key : Tape) : RetainTable n → Option (Fitted n (Fin n))
  | [] => none
  | (P,a)::tab => if key = packedMask P then some a.1 else childSelect key tab

def childAnswer (c : Fin n) (s : Option (Fitted n (Fin n))) : Fin n :=
  (s.map (fun v => sourceValue v.val c)).getD c

/-- Agreement on every bit string, without assuming the mask length. -/
theorem child_select (key : Tape) (c : Fin n) (tab : RetainTable n)
    (k : ℕ) (len : tab.length ≤ k) :
    (packedProbe c key k (packedTable tab)).1 = childAnswer c (childSelect key tab) := by
  induction tab generalizing k with
  | nil => cases k <;> rfl
  | cons p tab ih =>
    obtain ⟨P,a⟩ := p
    cases k with
    | zero => simp at len
    | succ k =>
      have size : (packedMask P).length = n := by simp [packedMask]
      let t := (packedWrite a.1 (packedTable tab)).1
      have drop : (packedMask P ++ t).drop n = t := by
        have h : (packedMask P ++ t).drop (packedMask P).length = t := List.drop_left
        rwa [size] at h
      have take : (packedMask P ++ t).take n = packedMask P := by
        have h : (packedMask P ++ t).take (packedMask P).length = packedMask P := List.take_left
        rwa [size] at h
      unfold t at drop take
      simp only [packedTable,packedProbe,childSelect,drop,take,(packedWrite_spec _ _).2]
      by_cases h : key = packedMask P
      · rw [if_pos h,if_pos h.symm,(packedRead_spec a.1 (packedTable tab) c).1]
        rfl
      · rw [if_neg h,if_neg (Ne.symm h)]
        exact ih k (Nat.le_of_succ_le_succ len)

#print axioms child_select
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_empty (c : Fin n) (tab : RetainTable n) :
    childAnswer c (childSelect [] tab) = c := by
  induction tab with
  | nil => rfl
  | cons p tab ih =>
    obtain ⟨P,a⟩ := p
    have ne : [] ≠ packedMask P := by
      intro h
      have size := congrArg List.length h
      simp only [packedMask,List.length_map,List.length_finRange,List.length_nil] at size
      omega
    rw [childSelect,if_neg ne]
    exact ih

#print axioms child_empty
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
