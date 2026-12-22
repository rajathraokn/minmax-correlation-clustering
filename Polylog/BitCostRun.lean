import Polylog.GuaranteeRun

/-! The size parameter is intrinsic to the input. Take the largest numerator or denominator bit length on either matrix restricted to the listed vertices. -/

namespace Polylog.Exact.Output
open Compile Polylog.Units
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Turing Polynomial Finset

section
def entryBits (x : ℚ) : ℕ := max x.num.natAbs.size x.den.size

def weightBits {V : Type} (G : Graph V) :=
  (G.verts ×ˢ G.verts).sup fun p =>
    max (entryBits (G.pos p.1 p.2)) (entryBits (G.neg p.1 p.2))

theorem entry_height {x : ℚ} {q : ℕ} (size : entryBits x ≤ q) : Height q x := by
  rw [entryBits,max_le_iff,Nat.size_le,Nat.size_le] at size
  refine ⟨size.2.le,?_⟩
  have den : (1:ℚ) ≤ x.den := by exact_mod_cast (show 1 ≤ x.den from x.den_pos)
  calc
    |x| ≤ |x| * (x.den:ℚ) := le_mul_of_one_le_right (abs_nonneg _) den
    _ = (x.num.natAbs:ℚ) := by
      rw [Nat.cast_natAbs,Int.cast_abs,← Rat.mul_den_eq_num,abs_mul,
        abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den)]
    _ ≤ 2^q := by exact_mod_cast size.1.le

theorem height_of_weights {V : Type} (G : Graph V) : InputHeight G (weightBits G) := by
  intro u hu v hv
  have le : max (entryBits (G.pos u v)) (entryBits (G.neg u v)) ≤ weightBits G :=
    Finset.le_sup (f := fun p : V × V =>
      max (entryBits (G.pos p.1 p.2)) (entryBits (G.neg p.1 p.2)))
      (mem_product.mpr ⟨hu,hv⟩ : (u,v) ∈ G.verts ×ˢ G.verts)
  exact ⟨entry_height (max_le_iff.mp le).1,entry_height (max_le_iff.mp le).2⟩
end

/-! Count the given vertex ranks, both weights at every ordered pair and all hard-neighbor identifiers. The estimate holds also on an empty vertex list. -/

section
theorem cubic_input (n q : ℕ) :
    ScaleInput.graphBound n q + 1 ≤ 64*(n+q+1)^3 := by
  have eq : 64*(n+q+1)^3 = ScaleInput.graphBound n q + 1 +
      (44*n^3 + 48*n^2*q + 16*n^2 + 186*n + 192*n*q^2 + 384*n*q +
        64*q^3 + 192*q^2 + 192*q + 63) := by
    unfold ScaleInput.graphBound ScaleInput.siteBound ScaleInput.weightBound
      ScaleInput.bagBound Dense.fieldBits
    ring
  rw [eq]
  exact Nat.le_add_right _ _

theorem input_size {V : Type} [LinearOrder V] (G : Graph V) [DecidableRel G.hard] :
    (graph (Induced.name G) G).length + 1 ≤ 64*(G.verts.card + weightBits G + 1)^3 := by
  have height : InputHeight (Induced.focus G) (weightBits G) := by
    intro u _ v _
    exact height_of_weights G u.val u.property v.val v.property
  have size := ScaleInput.graph_size (Induced.focus G) height rfl
  rw [Induced.card] at size
  rw [Induced.same_input]
  exact (Nat.add_le_add_right size 1).trans (cubic_input _ _)

theorem graph_clock {V : Type} [LinearOrder V] (G : Graph V) [DecidableRel G.hard]
    (P : Polynomial ℕ) :
    P.eval (graph (Induced.name G) G).length ≤
      (P.eval 1 + 1) * 64^P.natDegree * (G.verts.card + weightBits G + 1)^(3*P.natDegree) := by
  refine (clock_budget P le_rfl).trans ?_
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_size G) _)
end

/-! Keep the very same halting evaluation when replacing the polynomial clock by its upper bound in terms of vertex count and weight size. -/

section
theorem time_by_size (ε : ℝ) (he : 0 < ε) :
    ∃ (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)
      (C d : ℕ), 0 < C ∧
      ∀ (V : Type) [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
        (∃ h, G.feasible h) →
        let w := graph (Induced.name G) G
        ∃ y : Word, Correct G ε y ∧
          Nonempty (TM2OutputsInTime M (w.map input.invFun) (some (y.map output.invFun))
            (C * (G.verts.card + weightBits G + 1)^d)) := by
  obtain ⟨M,input,output,P,_,run⟩ := finite_machine ε he
  refine ⟨M,input,output,(P.eval 1 + 1) * 64^P.natDegree,3*P.natDegree,by positivity,?_⟩
  intro V ord G rel feasible
  obtain ⟨y,correct,⟨eval⟩⟩ := run V G feasible
  exact ⟨y,correct,⟨time_mono eval (graph_clock G P)⟩⟩
end

end Polylog.Exact.Output
