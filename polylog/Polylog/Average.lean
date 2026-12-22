import Polylog.Extend
import Polylog.Marked

namespace Polylog.Shared
open Finset

/-- One row: `n · (mean d)^2 ≤ ∑ d^2`, via `0 ≤ ∑ (d v - m)^2`. -/
lemma row_bound {β : Type*} (B : Finset β) (hB : B.Nonempty) (d : β → ℚ) :
    ((∑ v ∈ B, d v) / B.card) ^ 2 * B.card ≤ ∑ v ∈ B, d v ^ 2 := by
  have hn : (0 : ℚ) < B.card := by exact_mod_cast hB.card_pos
  obtain ⟨m, hm⟩ : ∃ m : ℚ, m = (∑ v ∈ B, d v) / B.card := ⟨_, rfl⟩
  rw [← hm]
  have hsum : ∑ v ∈ B, d v = m * B.card := by
    rw [hm]; field_simp
  have key : ∑ v ∈ B, (d v - m) ^ 2 = ∑ v ∈ B, d v ^ 2 - m ^ 2 * B.card := by
    have h : ∀ v ∈ B, (d v - m) ^ 2 = d v ^ 2 - 2 * m * d v + m ^ 2 := by
      intro v _; ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hnn : 0 ≤ ∑ v ∈ B, (d v - m) ^ 2 :=
    Finset.sum_nonneg fun v _ => sq_nonneg _
  linarith

variable {V : Type} {A D Y : Finset V} {d d₀ : Matrix V} {b z : ℚ}

theorem stable_mean (hA : A.Nonempty) (hD : D.Nonempty) (subA : A ⊆ Y)
    (subD : D ⊆ Y) (ba : b ≤ A.card) (bd : b ≤ D.card)
    (pb : 0 < b) (pz : 0 < z)
    (motion : ∑ u ∈ Y, ∑ v ∈ Y, (d u v-d₀ u v)^2 ≤ b^2*z^2/10000) :
    |mean A D d - mean A D d₀| ≤ z/100 := by
  have ab := row_bound (A ×ˢ D) (hA.product hD)
    (fun p => d p.1 p.2-d₀ p.1 p.2)
  rw [card_product,Nat.cast_mul,sum_product,sum_product] at ab
  have a : (mean A D d - mean A D d₀)^2 * (A.card * (D.card:ℚ)) ≤
      b^2*z^2/10000 := by
    simp only [mean,← sub_div,← sum_sub_distrib]
    refine ab.trans (le_trans ?_ motion)
    refine le_trans (sum_le_sum (s := A) (fun u _ =>
      sum_le_sum_of_subset_of_nonneg subD fun _ _ _ => sq_nonneg _)) ?_
    exact sum_le_sum_of_subset_of_nonneg subA fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  have small : (mean A D d - mean A D d₀)^2 ≤ (z/100)^2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos pb)).mp
    have le : b^2 ≤ A.card * (D.card:ℚ) := by
      rw [sq]
      exact mul_le_mul ba bd pb.le (pb.le.trans ba)
    exact (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans (a.trans_eq (by ring))
  rw [abs_le]
  constructor <;> nlinarith

theorem stable_row (u : V) (hD : D.Nonempty) (bd : b ≤ D.card) (pb : 0 < b) (pz : 0 < z)
    (motion : ∑ v ∈ D, (d u v-d₀ u v)^2 ≤ b*z^2/10000) :
    |(∑ v ∈ D, d u v) / D.card - (∑ v ∈ D, d₀ u v) / D.card| ≤ z/100 := by
  rw [← sub_div,← sum_sub_distrib]
  have a := (row_bound D hD (fun v => d u v-d₀ u v)).trans motion
  have small : ((∑ v ∈ D, (d u v-d₀ u v)) / D.card)^2 ≤ (z/100)^2 := by
    apply (mul_le_mul_iff_left₀ pb).mp
    exact (mul_le_mul_of_nonneg_left bd (sq_nonneg _)).trans (a.trans_eq (by ring))
  rw [abs_le]
  constructor <;> nlinarith

/-- All three mean bounds and the shared trial use one clock condition. -/
theorem progress {Q : Query V} {E : ℚ} (he : 0 < E) (pb : 0 < b)
    (left : Q.A ⊆ Y) (right : Q.D ⊆ Y) (ba : b ≤ Q.A.card) (bd : b ≤ Q.D.card)
    (low : 4096*E/10 ≤ mean Q.A Q.D d₀)
    (l : mean Q.A Q.A d₀ ≤ 6*(E/4096)) (r : mean Q.D Q.D d₀ ≤ 6*(E/4096))
    (motion : ∑ u ∈ Y, ∑ v ∈ Y, (d u v-d₀ u v)^2 ≤ b^2*(E/4096)^2/10000) :
    128*E ≤ Q.score d ∧ Trial Y E b d₀ d := by
  have z : 0 < E/4096 := by positivity
  have p := abs_le.mp (stable_mean Q.left Q.right left right ba bd pb z motion)
  have q := abs_le.mp (stable_mean Q.left Q.left left left ba ba pb z motion)
  have t := abs_le.mp (stable_mean Q.right Q.right right right bd bd pb z motion)
  refine ⟨Q.gap he d (by linarith) (by linarith) (by linarith),old_trial he ?_⟩
  linarith only [motion,mul_nonneg (sq_nonneg b) (sq_nonneg E)]

end Polylog.Shared
