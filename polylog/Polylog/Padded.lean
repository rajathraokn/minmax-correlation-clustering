import Polylog.Base
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

namespace Polylog.Padded

open Finset

/-- `x` lies in the `k`-th padded closed interval
`[a + 3wk - w/4, a + 3w(k+1) + w/4]`. -/
abbrev InI (a w : ℚ) (k : ℕ) (x : ℚ) : Prop :=
  a + 3 * w * k - w / 4 ≤ x ∧ x ≤ a + 3 * w * (k + 1) + w / 4

lemma two_apart {a w x : ℚ} (hw : 0 < w) {j k : ℕ}
    (hj : InI a w j x) (hk : InI a w k x) (h : j + 2 ≤ k) : False := by
  have h' : (j : ℚ) + 2 ≤ k := by exact_mod_cast h
  obtain ⟨-, hj2⟩ := hj
  obtain ⟨hk1, -⟩ := hk
  nlinarith [mul_le_mul_of_nonneg_left h' hw.le]

lemma card_le_two_of_close (S : Finset ℕ)
    (hS : ∀ j ∈ S, ∀ k ∈ S, k < j + 2) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · calc S.card ≤ (Finset.Ico (S.min' h) (S.min' h + 2)).card :=
          Finset.card_le_card fun k hk =>
            Finset.mem_Ico.2 ⟨S.min'_le k hk, hS _ (S.min'_mem h) k hk⟩
      _ = 2 := by simp

/-- Any scalar lies in at most two of the padded intervals. -/
theorem card_filter_le_two (a w : ℚ) (hw : 0 < w) (P : ℕ) (x : ℚ) :
    ((range P).filter (fun k => InI a w k x)).card ≤ 2 := by
  apply card_le_two_of_close
  intro j hj k hk
  rw [Finset.mem_filter] at hj hk
  by_contra hlt
  exact two_apart hw hj.2 hk.2 (not_lt.1 hlt)

/-- Incidence double counting. -/
lemma double_count {ι : Type*} (pts : Finset ι) (f : ι → ℚ) (a w : ℚ) (P : ℕ) :
    ∑ k ∈ range P, (pts.filter (fun i => InI a w k (f i))).card
      = ∑ i ∈ pts, ((range P).filter (fun k => InI a w k (f i))).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma total_le {ι : Type*} (pts : Finset ι) (f : ι → ℚ) (a w : ℚ) (hw : 0 < w)
    (P : ℕ) :
    ∑ k ∈ range P, (pts.filter (fun i => InI a w k (f i))).card ≤ 2 * pts.card := by
  rw [double_count]
  calc ∑ i ∈ pts, ((range P).filter (fun k => InI a w k (f i))).card
      ≤ ∑ _i ∈ pts, 2 :=
        Finset.sum_le_sum fun i _ => card_filter_le_two a w hw P (f i)
    _ = 2 * pts.card := by simp [mul_comm]

/-- Exclusion uses integer comparisons, also when s is below H. -/
def heavy {ι : Type*} (pts : Finset ι) (f : ι → ℚ) (a w : ℚ) (P s H : ℕ) :=
  (range P).filter fun k => s < 4*H*(pts.filter fun i => InI a w k (f i)).card

theorem heavy_bound {ι : Type*} (pts : Finset ι) (f : ι → ℚ) (a w : ℚ) (P s H : ℕ)
    (hw : 0 < w) (hn : pts.card ≤ s) :
    (heavy pts f a w P s H).card ≤ 8*H := by
  let T := heavy pts f a w P s H
  let c (k) := (pts.filter fun i => InI a w k (f i)).card
  have b : T.card*(s+1) ≤ 8*H*s := by
    calc
      _ = ∑ _k ∈ T, (s+1) := by simp
      _ ≤ ∑ k ∈ T, 4*H*c k := sum_le_sum fun k hk => (mem_filter.mp hk).2
      _ ≤ ∑ k ∈ range P, 4*H*c k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ ≤ 4*H*(2*s) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ ((total_le pts f a w hw P).trans (Nat.mul_le_mul_left _ hn))
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right (b.trans (Nat.mul_le_mul_left _ (Nat.le_succ s))) (by omega)

end Polylog.Padded
