import Polylog.RivalRun

/-! The bound for all input sizes also gives the usual log n factor on n at least two. The change of constant is independent of the graph and of the optimum. -/

namespace Polylog.Exact.Output
open Compile Polylog.Units
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Turing Polynomial Finset

section
theorem ordinary_log {ε : ℝ} (he : 0 < ε) {n : ℕ} (size : 2 ≤ n) {B : ℝ} (nn : 0 ≤ B) :
    Induced.factor ε * Real.log (2*(n:ℝ))^(3+ε) * B ≤
      (Induced.factor ε * (2:ℝ)^(3+ε)) * Real.log (n:ℝ)^(3+ε) * B := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast size
  have log2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn
  have le : Real.log (2*(n:ℝ)) ≤ 2 * Real.log (n:ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [log2]
  have lift := Real.rpow_le_rpow (Induced.log_nonneg n) le (show 0 ≤ 3+ε by linarith)
  rw [Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith only [hn]))] at lift
  rw [mul_assoc (Induced.factor ε) ((2:ℝ)^(3+ε)) (Real.log (n:ℝ)^(3+ε))]
  have coeff : 0 ≤ Induced.factor ε := by
    have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold Induced.factor
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lift coeff) nn
end

/-! An answer is compared with every feasible partition using its pairwise relation. Both sums charge a separated positive pair and an unseparated negative pair at the incident vertex. -/

section
variable {V : Type} [LinearOrder V]

def Competitive (G : Graph V) (ε : ℝ) (out : Word) : Prop :=
  out.head? = some true ∧ G.feasible (decode G out) ∧
  ∀ (R : V → V → Prop) [DecidableRel R], Admissible G R →
    ∀ B : ℚ, (∀ u ∈ G.verts, (∑ v ∈ G.verts, if R u v then G.neg u v else G.pos u v) ≤ B) →
    ∀ u ∈ G.verts, (G.load (decode G out) u : ℝ) ≤
      Induced.factor ε * Real.log (2*(G.verts.card:ℝ))^(3+ε) * (B:ℝ)

theorem competitive_of_correct {G : Graph V} {ε : ℝ} {out : Word}
    (ok : Correct G ε out) : Competitive G ε out :=
  ⟨ok.1,ok.2.1,fun R _ legal => against_partition ok R legal⟩

theorem conventional_bound {G : Graph V} {ε : ℝ} (he : 0 < ε)
    (size : 2 ≤ G.verts.card) {out : Word} (ok : Competitive G ε out)
    (R : V → V → Prop) [DecidableRel R] (legal : Admissible G R)
    {B : ℚ} (nn : 0 ≤ B)
    (upper : ∀ u ∈ G.verts, (∑ v ∈ G.verts, if R u v then G.neg u v else G.pos u v) ≤ B) :
    ∀ u ∈ G.verts, (G.load (decode G out) u : ℝ) ≤
      (Induced.factor ε * (2:ℝ)^(3+ε)) * Real.log (G.verts.card:ℝ)^(3+ε) * (B:ℝ) := by
  intro u hu
  exact (ok.2.2 R legal B upper u hu).trans (ordinary_log he size (by exact_mod_cast nn))
end

/-! One machine works for every finite weighted instance at fixed accuracy. A hard self-pair at a listed vertex is exactly the obstruction to feasibility. -/

section
theorem general_graph (ε : ℝ) (he : 0 < ε) :
    ∃ (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)
      (C d : ℕ), 0 < C ∧
      ∀ (V : Type) [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
        (∀ u ∈ G.verts, ¬ G.hard u u) →
        let w := graph (Induced.name G) G
        ∃ y : Word, Nonempty (TM2OutputsInTime M (w.map input.invFun) (some (y.map output.invFun))
          (C * (G.verts.card + weightBits G + 1)^d)) ∧ Competitive G ε y := by
  obtain ⟨M,input,output,C,d,pos,run⟩ := time_by_size ε he
  refine ⟨M,input,output,C,d,pos,?_⟩
  intro V ord G rel apart
  obtain ⟨y,correct,timed⟩ := run V G ((feasible_iff_no_loops G).mpr apart)
  exact ⟨y,timed,competitive_of_correct correct⟩
end

end Polylog.Exact.Output
