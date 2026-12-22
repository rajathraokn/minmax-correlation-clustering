import Polylog.Base
import Mathlib.Data.Finset.Max

/-! A rational one-dimensional LP can be reduced to the origin and
the boundary points. We include the redundant row for a known
lower bound on the objective, so the downhill direction always
meets a wall when the objective slope is nonzero. -/
namespace Polylog.Exact
open Finset
variable {F : Type}

private theorem direction (v t : ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ d*v ≤ 0 ∧ (d*v = 0 → d*t ≤ 0) := by
  rcases lt_trichotomy v 0 with h|h|h
  · exact ⟨1,one_ne_zero,by linarith,by intro q; linarith⟩
  · rcases le_total t 0 with h'|h'
    · exact ⟨1,one_ne_zero,by linarith,by intro; linarith⟩
    · exact ⟨-1,by norm_num,by linarith,by intro; linarith⟩
  · exact ⟨-1,by norm_num,by linarith,by intro q; linarith⟩

theorem endpoint (R : List F) (a b : F → ℚ) (t v : ℚ)
    (ok : ∀ f ∈ R, a f + t*b f ≤ 0) (bound : ∃ f ∈ R, b f = -v) :
    ∃ s : ℚ, (s = 0 ∨ ∃ f ∈ R, s = -(a f)/b f) ∧
      (∀ f ∈ R, a f + s*b f ≤ 0) ∧ s*v ≤ t*v := by
  classical
  obtain ⟨d,hd,down,tie⟩ := direction v t
  let S := R.toFinset.filter (fun f => 0 < d*b f)
  have mem (f) : f ∈ S ↔ f ∈ R ∧ 0 < d*b f := by simp [S]
  by_cases hs : S.Nonempty
  · let step (f : F) := -(a f+t*b f)/(d*b f)
    obtain ⟨g,hg,least⟩ := exists_min_image S step hs
    obtain ⟨hgr,pos⟩ := (mem g).mp hg
    have nonneg : 0 ≤ step g := div_nonneg (neg_nonneg.mpr (ok _ hgr)) pos.le
    have edge : step g*(d*b g) = -(a g+t*b g) := div_mul_cancel₀ _ pos.ne'
    have nz : b g ≠ 0 := right_ne_zero_of_mul pos.ne'
    refine ⟨t + step g*d,Or.inr ⟨g,hgr,?_⟩,?_,?_⟩
    · apply (eq_div_iff nz).mpr
      linarith only [edge]
    · intro f hf
      have h : step g*(d*b f) ≤ -(a f + t*b f) := by
        rcases lt_or_ge 0 (d*b f) with rise|fall
        · exact (le_div_iff₀ rise).mp (least _ ((mem f).mpr ⟨hf,rise⟩))
        · exact (mul_nonpos_of_nonneg_of_nonpos nonneg fall).trans
            (neg_nonneg.mpr (ok _ hf))
      linarith only [h]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos nonneg down]
  · have all (f) (hf : f ∈ R) : d*b f ≤ 0 :=
      le_of_not_gt fun h => hs ⟨f,(mem f).mpr ⟨hf,h⟩⟩
    obtain ⟨g,hg,bg⟩ := bound
    have up := all _ hg
    rw [bg,mul_neg] at up
    have flat : d*v = 0 := by linarith
    have hv : v = 0 := (mul_eq_zero.mp flat).resolve_left hd
    refine ⟨0,Or.inl rfl,?_,by simp [hv]⟩
    intro f hf
    have sign : 0 ≤ t*b f := by
      rcases lt_or_gt_of_ne hd with hd'|hd'
      · exact mul_nonneg (nonneg_of_mul_nonpos_right (tie flat) hd')
          (nonneg_of_mul_nonpos_right (all _ hf) hd')
      · exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonpos_right (tie flat) hd')
          (nonpos_of_mul_nonpos_right (all _ hf) hd')
    linarith only [ok _ hf,sign]

end Polylog.Exact
