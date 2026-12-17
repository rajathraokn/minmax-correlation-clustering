import CorrelationClustering.AstraDeviceUnpark

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def callLeaf := seqTable (seqTable parkLeaf leafMachine (fun _ => .inl .start))
  unparkLeaf (fun _ => .mask)

def callTime (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z : Tape) :=
  parkTime n z+1+leafTime n+1+unparkTime (packedMask Q).reverse (decisionLog H U f b z)

/-- The decision tapes alone suffice to generate the identity answer
and to restore every saved bit before the parent resumes. -/
theorem call_leaf (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z : Tape) :
    Stops callLeaf (.inl (.inl .start),decisionOut Q H U f b z [])
      (.inr .done,decisionOut Q H U f b z (writtenIds (List.finRange n) []))
      (callTime Q H U f b z) := by
  have start := park_run Q H U f b z
  have mid := leaf_run n (parkedGrid Q H U f b z) []
  have last := unpark_run (packedMask Q).reverse (gridTape f) (decisionLog H U f b z)
    (writtenIds (List.finRange n) [])
  have h := seq_stops (q := leafMachine) (fun _ => .inl .start) start mid
  exact seq_stops (q := unparkLeaf) (fun _ => .mask) h last

#print axioms call_leaf
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem call_time (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z : Tape) :
    callTime Q H U f b z ≤ 2*(63*(n+2)^3)+4*z.length := by
  have flags : (splitFlags U f b).length ≤ n*(1+2)+1 := by
    have h := framed_length (fun i => [decide (f i = b),maskBit U i]) (List.finRange n) 2
      (fun _ _ => le_rfl)
    rw [List.length_finRange] at h
    exact h
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have cost : 25*n+9*labelWidth n+21 ≤ 63*(n+2)^3 := by
    nlinarith [Nat.zero_le (n^3)]
  have l := leaf_time n
  simp only [callTime,parkTime,unparkTime,List.length_reverse,decisionLog,protect_length,
    List.length_append,show (packedMask H).length = n by simp [packedMask],
    show (packedMask Q).length = n by simp [packedMask],heavyWidth,unary,
    List.length_replicate,List.length_cons]
  omega

#print axioms call_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem call_budget (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z : Tape) (hn : 0 < n) :
    callTime Q H U f b z ≤ passBudget n+4*z.length := by
  exact (call_time Q H U f b z).trans (Nat.add_le_add_right
    (Nat.le_mul_of_pos_left _ hn) _)

#print axioms call_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
