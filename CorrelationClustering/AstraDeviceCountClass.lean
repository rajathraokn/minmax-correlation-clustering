import CorrelationClustering.AstraDeviceCountRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words

theorem count_cap (n : ℕ) :
    countCost n (labelWidth n) + 1 + 60*(n+2)^3 ≤ 63*(n+2)^3 := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold countCost
  nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3)]

#print axioms count_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

def countedClass := seqTable counter singleClass (fun _ => Sum.inl CopyPC.loop)

/-- The input contains a unary size, one centre, the protected source
table and a reversed membership mask. All vertex codes are generated. -/
theorem counted_class (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (c : Fin n) (U : Finset (Fin n)) (s : Tape) :
    let xs := List.finRange n
    let src := (sourceLabels xs get cs j L).1.val
    let t := rowInput id none src.rows s
    let hits := (classScan xs U (wireLabel src id) c).1
    runFor countedClass (63*(n+2)^3)
      (liftCfg Sum.inl (countedStart c t (packedMask U).reverse)) =
      some (.inr (.inr (.inr (some (decide hits.Nonempty)))),packedMask hits,protect t [],[],[]) := by
  intro xs src t hits
  have p := counter_stops c t (packedMask U).reverse
  obtain ⟨k,b,h⟩ := (runFor_iff _ _ _ _).mp (single_class get cs j L c U s)
  rw [runFor_iff]
  refine ⟨countCost n (labelWidth n)+1+k,(Nat.add_le_add_left b _).trans (count_cap n),?_⟩
  exact seq_stops (q := singleClass) (fun _ => Sum.inl CopyPC.loop) p h

#print axioms counted_class
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
