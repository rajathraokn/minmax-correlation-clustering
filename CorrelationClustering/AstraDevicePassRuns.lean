import CorrelationClustering.AstraDeviceRunBudget

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

/-- Two prepared calls per centre fit the per-pass budget. Each time is
witnessed by the actual transition table and the specified halting state.
The cost of composing the calls is separate. -/
theorem pass_runs (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (P U : Finset (Fin n)) (s : Tape) :
    let xs := List.finRange n
    let src := (sourceLabels xs get cs j L).1.val
    let t := rowInput id none src.rows s
    let run := fun (c : Fin n) (S : Finset (Fin n)) (k : ℕ) =>
      let hits := (classScan xs S (wireLabel src id) c).1
      Stops countedClass (liftCfg Sum.inl (countedStart c t (packedMask S).reverse))
        (.inr (.inr (.inr (some (decide hits.Nonempty)))),packedMask hits,protect t [],[],[]) k
    ∃ a b : Fin n → ℕ, (∀ c, run c P (a c) ∧ run c U (b c)) ∧
      (∑ c, (a c + b c)) ≤ passBudget n := by
  intro xs src t run
  have h (S : Finset (Fin n)) (c : Fin n) : ∃ k ≤ 63*(n+2)^3, run c S k :=
    (runFor_iff _ _ _ _).mp (counted_class get cs j L c S s)
  choose a ha ra using h P
  choose b hb rb using h U
  refine ⟨a,b,fun c => ⟨ra c,rb c⟩,?_⟩
  calc
    _ ≤ ∑ _c : Fin n, 2*(63*(n+2)^3) := by
      apply Finset.sum_le_sum
      intro c _
      rw [two_mul]
      exact Nat.add_le_add (ha c) (hb c)
    _ = passBudget n := by simp [passBudget]

#print axioms pass_runs
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
