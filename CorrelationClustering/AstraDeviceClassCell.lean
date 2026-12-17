import CorrelationClustering.AstraDeviceClassField

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev ClassTask (n : ℕ) := GridPass n × Fin n

def classArgs (U : Finset (Fin n)) (d : ClassTask n) :=
  (rawStart d.2 (rowInput id none d.1.1.val.rows []) U).2

def classValue (U : Finset (Fin n)) (d : ClassTask n) :=
  (classScan (List.finRange n) U (wireLabel d.1.1.val id) d.2).1

abbrev ClassCellPC := Sum RawPC ClassFieldPC
def classCell : Table ClassCellPC := seqTable rawClass classField (fun _ => .erase)
def classEntry : ClassCellPC := .inl (.inl .start)

def classTrace (U : Finset (Fin n)) (d : ClassTask n) (i : ℕ) :=
  Stops classCell (classEntry,classArgs U d)
    (.inr .done,protect (packedMask (classValue U d)) [],[],[],[]) i

def classFee (U : Finset (Fin n)) (d : ClassTask n) (i : ℕ) :=
  gatherCost (classArgs U d) i (protect (packedMask (classValue U d)) []) []

theorem class_cell (U : Finset (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (cs : List (Fin n)) (j L : ℕ) (P : Finset (Fin n)) (c : Fin n) :
    let src := (sourceLabels (List.finRange n) get cs j L).1
    let d : ClassTask n := ((src,P),c)
    ∃ i, classTrace U d i ∧ classFee U d i ≤ 400*(n+2)^3 := by
  intro src d
  let t := rowInput id none src.val.rows []
  obtain ⟨i,hi,run⟩ := (runFor_iff _ _ _ _).mp (raw_class get cs j L c U)
  have tail := class_field (packedMask (classValue U d)) (protect t [])
  refine ⟨_,seq_stops (q := classField) (fun _ => .erase) run tail,?_⟩
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have len : src.val.rows.length = n := src.property.trans List.length_finRange
  have span : (classArgs U d).2.1 = t := rfl
  unfold classFee gatherCost
  rw [span]
  simp only [protect_length,packedMask,List.length_map,List.length_finRange,t,rowInput,
    List.length_append,wire_length,len,wireSize,List.length_nil,wordBits,field_length]
  nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms class_cell
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
