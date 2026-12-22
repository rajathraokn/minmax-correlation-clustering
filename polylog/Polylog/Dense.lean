import Polylog.Base

namespace Polylog.Anchor
open Finset

theorem ball_stable {α : Type*} [DecidableEq α] (d d0 : α → α → ℚ)
    (Y0 F : Finset α) (p : α) (h : ℕ) (z : ℚ) (hz : 0 < z)
    (hball : h ≤ (F.filter (fun v => d p v ≤ 2 * z)).card)
    (hnew : ((F \ Y0).card : ℚ) ≤ h / 100)
    (hsum : ∑ v ∈ Y0, (d p v - d0 p v) ^ 2 ≤ h * z ^ 2 / 10000) :
    (h + 1) / 2 ≤ (Y0.filter (fun v => d0 p v ≤ 3 * z)).card := by
  let G := Y0.filter (fun v => d0 p v ≤ 3 * z)
  let B := Y0.filter (fun v => z ^ 2 < (d p v - d0 p v) ^ 2)
  have hsub : F.filter (fun v => d p v ≤ 2 * z) ⊆ (F \ Y0) ∪ G ∪ B := by
    intro v hv
    rw [Finset.mem_filter] at hv
    by_cases h0 : v ∈ Y0
    · by_cases h3 : d0 p v ≤ 3 * z
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h0, h3⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h0, ?_⟩)
        push Not at h3
        nlinarith [mul_pos (by linarith : (0:ℚ) < d0 p v - d p v - z)
                           (by linarith : (0:ℚ) < d0 p v - d p v + z)]
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hv.1, h0⟩))
  have hcard : (h : ℚ) ≤ (F \ Y0).card + G.card + B.card := by
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hball.trans h1
  have hBz : (B.card : ℚ) * z ^ 2 ≤ h / 10000 * z ^ 2 := by
    have e1 : B.card • z ^ 2 ≤ ∑ v ∈ B, (d p v - d0 p v) ^ 2 := by
      rw [← sum_const]
      exact sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    have e2 : ∑ v ∈ B, (d p v - d0 p v) ^ 2 ≤ ∑ v ∈ Y0, (d p v - d0 p v) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
    rw [nsmul_eq_mul] at e1
    linarith
  have hBle : (B.card : ℚ) ≤ h / 10000 := (mul_le_mul_iff_left₀ (sq_pos_of_pos hz)).mp hBz
  have hh : (h : ℚ) ≤ 2 * G.card := by
    have : (0:ℚ) ≤ h := Nat.cast_nonneg h
    linarith
  have hh' : h ≤ 2 * G.card := by exact_mod_cast hh
  change (h+1)/2 ≤ G.card
  omega

end Polylog.Anchor
