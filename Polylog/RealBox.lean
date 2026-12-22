import Polylog.BoxModel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A rational projection that respects finitely many inequalities.
No continuity or global order preservation of the projection is required. -/
namespace Polylog.Exact.Faces
open Finset
variable {I : Type} [Fintype I]

theorem positive_dual (s : I → ℝ) (nn : ∀ i, 0 ≤ s i) :
    ∃ g : Module.Dual ℚ ℝ, g 1 = 1 ∧ ∀ i, 0 ≤ g (s i) := by
  classical
  obtain ⟨g,one⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ) ≠ 0)
  by_cases ok : ∀ i, 0 ≤ g (s i)
  · exact ⟨g,one,ok⟩
  let d : ℝ →ₗ[ℚ] ℝ := LinearMap.id - (Algebra.linearMap ℚ ℝ).comp g
  have act (x : ℝ) : d x = x - (g x : ℝ) := rfl
  let L := univ.filter fun i => 0 < d (s i)
  have ex : L.Nonempty := by
    push Not at ok
    obtain ⟨i,hi⟩ := ok
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [act]
    exact sub_pos.mpr (lt_of_lt_of_le (by exact_mod_cast hi) (nn i))
  obtain ⟨j,hj,best⟩ := exists_min_image L (fun i => s i / d (s i)) ex
  have pos := (mem_filter.mp hj).2
  let t := s j / d (s j)
  let f : ℝ →ₗ[ℚ] ℝ := LinearMap.id - t • d
  have app (x) : f x = x - t*d x := rfl
  have f1 : f 1 = 1 := by rw [app,act,one]; simp
  have nonneg (i) : 0 ≤ f (s i) := by
    rw [app,sub_nonneg]
    by_cases h : 0 < d (s i)
    · exact (le_div_iff₀ h).mp (best i (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (nn j) pos.le)
      (le_of_not_gt h)).trans (nn i)
  have eq : f (s j) = 0 := by rw [app,show t = s j / d (s j) from rfl,div_mul_cancel₀ _ pos.ne',sub_self]
  have drop : (univ.filter fun i => f (s i) ≠ 0) ⊂ (univ.filter fun i => s i ≠ 0) := by
    constructor
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _,fun z => (mem_filter.mp hi).2 ?_⟩
      rw [z,map_zero]
    · intro sub
      have nz : s j ≠ 0 := by intro z; rw [z,map_zero] at pos; exact lt_irrefl _ pos
      exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,nz⟩))).2 eq
  obtain ⟨u,u1,un⟩ := positive_dual (fun i => f (s i)) nonneg
  exact ⟨u.comp f,by rw [LinearMap.comp_apply,f1,u1],un⟩
termination_by (univ.filter fun i => s i ≠ 0).card
decreasing_by exact card_lt_card drop

end Polylog.Exact.Faces

namespace Polylog.Exact.Faces.Question
open Finset
variable {I K : Type} [Fintype K] (Q : Question I K)

def RealCube := ∃ x : K → ℝ,
  (∀ i, ∑ j, (Q.A i j : ℝ) * x j ≤ Q.rhs i) ∧ ∀ j, |x j| ≤ 1

theorem cube_real (ok : Q.Cube) : Q.RealCube := by
  obtain ⟨x,rows,box⟩ := ok
  refine ⟨fun j => (x j:ℝ),fun i => ?_,fun j => ?_⟩
  · have h := rows i
    unfold Gram.cost at h
    have le : ((∑ j, (Q.A i j:ℚ) * x j : ℚ):ℝ) ≤ ((Q.rhs i:ℚ):ℝ) := Rat.cast_le.mpr h
    push_cast at le
    exact le
  · have le : ((|x j|:ℚ):ℝ) ≤ ((1:ℚ):ℝ) := Rat.cast_le.mpr (box j)
    push_cast at le
    exact le

theorem real_cube [Fintype I] (ok : Q.RealCube) : Q.Cube := by
  obtain ⟨x,rows,box⟩ := ok
  let s : I ⊕ K ⊕ K → ℝ
    | .inl i => (Q.rhs i:ℝ) - ∑ j, (Q.A i j:ℝ) * x j
    | .inr (.inl j) => 1 - x j
    | .inr (.inr j) => 1 + x j
  have nn (i) : 0 ≤ s i := by
    rcases i with i|j|j
    · exact sub_nonneg.mpr (rows i)
    · exact sub_nonneg.mpr (abs_le.mp (box j)).2
    · exact neg_le_iff_add_nonneg'.mp (abs_le.mp (box j)).1
  obtain ⟨g,one,h⟩ := positive_dual s nn
  have z (n : ℤ) (y : ℝ) : g ((n:ℝ)*y) = (n:ℚ)*g y := by
    rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
  have c (n : ℤ) : g (n:ℝ) = (n:ℚ) := by simpa [one] using z n 1
  refine ⟨fun j => g (x j),fun i => ?_,fun j => abs_le.mpr ⟨?_,?_⟩⟩
  · have le := h (.inl i)
    simp only [s,map_sub,map_sum,z,c,sub_nonneg] at le
    exact le
  · have le := h (.inr (.inr j))
    simp only [s,map_add,one] at le
    linarith
  · have le := h (.inr (.inl j))
    simpa only [s,map_sub,one,sub_nonneg] using le

theorem cube_iff_real [Fintype I] : Q.Cube ↔ Q.RealCube :=
  ⟨Q.cube_real,Q.real_cube⟩

end Polylog.Exact.Faces.Question

namespace Polylog.Shared.LP.Model
variable {V I : Type} [DecidableEq I] [DecidableEq V] (D : Model V I) (m h : ℕ)
    (oracle : D.Ask m → Bool)

theorem byRealBox_spec {K : Set (I → ℚ)} (p : Projects D.active K D.rows D.value)
    (ht : D.DenseHeight m h) (ok : ∀ q, oracle q = true ↔ q.RealCube) :
    Decision D.active m K (D.byBox m h oracle) :=
  D.byBox_spec m h oracle p ht (fun q => (ok q).trans q.cube_iff_real.symm)

end Polylog.Shared.LP.Model
