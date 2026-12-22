import Polylog.EngineRun
import Polylog.DecodedRun

/-! The whole program has one polynomial evaluated at the length of the input bit string. Its coefficients give an explicit monomial upper bound, including on an empty input. -/

namespace Polylog.Exact.Output
open Compile Polylog.Units
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Turing Polynomial Finset

section
theorem clock_budget (P : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) :
    P.eval n ≤ (P.eval 1 + 1) * (m + 1) ^ P.natDegree := by
  rw [eval_eq_sum_range,eval_eq_sum_range (x := 1)]
  calc
    ∑ i ∈ range (P.natDegree + 1), P.coeff i * n ^ i
        ≤ ∑ i ∈ range (P.natDegree + 1), P.coeff i * (m + 1) ^ P.natDegree := by
      apply sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left (show n ≤ m+1 by omega) i).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = (∑ i ∈ range (P.natDegree + 1), P.coeff i * 1 ^ i) * (m + 1) ^ P.natDegree := by
      rw [sum_mul]
      simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
end

/-! For a fixed accuracy, choose one finite machine and clock before quantifying over graphs. The output alphabet is transported by the same equivalence for every instance. -/

section
theorem approximation (ε : ℝ) (he : 0 < ε) : Approximation ε :=
  from_interpreters ReadBits.uniform_turn ε he

theorem finite_machine (ε : ℝ) (he : 0 < ε) :
    ∃ (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool) (P : Polynomial ℕ),
      (∀ n : ℕ, P.eval n ≤ (P.eval 1 + 1) * (n + 1) ^ P.natDegree) ∧
      ∀ (V : Type) [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
        (∃ h, G.feasible h) →
        let w := graph (Induced.name G) G
        ∃ y : Word, Correct G ε y ∧
          Nonempty (TM2OutputsInTime M (w.map input.invFun) (some (y.map output.invFun))
            (P.eval w.length)) := by
  obtain ⟨run,⟨machine⟩,ok⟩ := approximation ε he
  let m := machine.toTM2
  refine ⟨m.tm,m.inputAlphabet,m.outputAlphabet,m.time,fun _ => clock_budget _ le_rfl,?_⟩
  intro V ord G rel feasible
  let w := graph (Induced.name G) G
  exact ⟨run w,ok V G feasible,⟨m.outputsFun w⟩⟩
end

end Polylog.Exact.Output
