import CorrelationClustering.AstraDeviceKeys

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words

theorem scan_cost (n : ℕ) :
    copyCost n + 1 + (n*(60*(n+2)^2+5)+n+2) ≤ 60*(n+2)^3 := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold copyCost
  calc
    _ ≤ n*(4*(n+1)+3)+(n+1+1)+1+(n*(60*(n+2)^2+5)+n+2) := by gcongr
    _ ≤ 60*(n+2)^3 := by nlinarith [Nat.zero_le (n^2)]

#print axioms scan_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

def singleClass := seqTable copier packedClass (fun _ => Sum.inl (Sum.inr none))

/-- One centre word, a unary size, the fixed list of vertex codes,
a reversed input mask and the table of source rows suffice. The
centre is copied internally. The class and its nonemptiness flag
come from the same halting run. -/
theorem single_class (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (c : Fin n) (U : Finset (Fin n)) (s : Tape) :
    let xs := List.finRange n
    let src := (sourceLabels xs get cs j L).1.val
    let t := rowInput id none src.rows s
    let hits := (classScan xs U (wireLabel src id) c).1
    runFor singleClass (60*(n+2)^3)
      (liftCfg Sum.inl (singleKey c t (packedMask U).reverse)) =
      some (.inr (.inr (some (decide hits.Nonempty))),packedMask hits,protect t [],[],[]) := by
  intro xs src t hits
  have p := copy_stops c t (packedMask U).reverse
  obtain ⟨k,b,h⟩ := (runFor_iff _ _ _ _).mp (packed_class get cs j L c U s)
  rw [runFor_iff]
  refine ⟨copyCost n+1+k,(Nat.add_le_add_left b _).trans (scan_cost n),?_⟩
  exact seq_stops (q := packedClass) (fun _ => Sum.inl (Sum.inr none)) p h

#print axioms single_class
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
