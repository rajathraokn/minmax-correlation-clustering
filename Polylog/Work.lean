import Polylog.Base
import Mathlib.Data.Fintype.Card

/-! Count both kinds of recursive children by one size, capacity times
reference capacity. Children are indexed by creation, including retries. -/
namespace Polylog.Work

open Finset

/-- `Cert H b s n`: there is a tree with root size `s` and `n` nodes in total. -/
inductive Cert (H b : ℕ) : ℕ → ℕ → Prop
  | node (s : ℕ) (hs : 1 ≤ s) (g : ℕ) (hg : g ≤ H ^ 2)
      (Q : Fin g → ℕ) (hQ : ∀ i, H ≤ Q i)
      (m : Fin g → ℕ) (hm : ∀ i, m i ≤ Q i ^ b)
      (t n : (i : Fin g) → Fin (m i) → ℕ)
      (ht : ∀ i j, t i j * Q i ≤ s)
      (hc : ∀ i j, Cert H b (t i j) (n i j)) :
      Cert H b s (1 + ∑ i, ∑ j, n i j)

/-- Bound for one group. -/
theorem group_bound {b s Q m : ℕ} (hQ : 0 < Q) (hm : m ≤ Q ^ b)
    (t n : Fin m → ℕ) (ht : ∀ j, t j * Q ≤ s)
    (ih : ∀ j, n j ≤ 2 * t j ^ (b + 3)) :
    (∑ j, n j) * Q ^ 3 ≤ 2 * s ^ (b + 3) := by
  have h1 : ∀ j, n j * Q ^ (b + 3) ≤ 2 * s ^ (b + 3) := by
    intro j
    calc n j * Q ^ (b + 3) ≤ 2 * t j ^ (b + 3) * Q ^ (b + 3) :=
          Nat.mul_le_mul_right _ (ih j)
      _ = 2 * (t j * Q) ^ (b + 3) := by rw [mul_pow]; ring
      _ ≤ 2 * s ^ (b + 3) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ht j) _)
  have h2 : (∑ j, n j) * Q ^ (b + 3) ≤ m * (2 * s ^ (b + 3)) := by
    rw [Finset.sum_mul]
    calc ∑ j, n j * Q ^ (b + 3) ≤ ∑ _j : Fin m, 2 * s ^ (b + 3) :=
          Finset.sum_le_sum (fun j _ => h1 j)
      _ = m * (2 * s ^ (b + 3)) := by simp
  have h3 : Q ^ b * ((∑ j, n j) * Q ^ 3) ≤ Q ^ b * (2 * s ^ (b + 3)) := by
    calc Q ^ b * ((∑ j, n j) * Q ^ 3) = (∑ j, n j) * Q ^ (b + 3) := by ring
      _ ≤ m * (2 * s ^ (b + 3)) := h2
      _ ≤ Q ^ b * (2 * s ^ (b + 3)) := Nat.mul_le_mul_right _ hm
  exact le_of_mul_le_mul_left h3 (pow_pos hQ b)

/-- Main theorem: total node count ≤ 2·s^(b+3). -/
theorem Cert.bound {H b : ℕ} (hH : 2 ≤ H) {s n : ℕ} (h : Cert H b s n) :
    n ≤ 2 * s ^ (b + 3) := by
  induction h with
  | node s hs g hg Q hQ m hm t n ht hc ih =>
    have hS1 : 0 < s ^ (b + 3) := pow_pos hs _
    have hG : ∀ i, (∑ j, n i j) * H ^ 3 ≤ 2 * s ^ (b + 3) := by
      intro i
      have hQi : 0 < Q i := by have := hQ i; omega
      calc (∑ j, n i j) * H ^ 3 ≤ (∑ j, n i j) * Q i ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hQ i) 3)
        _ ≤ 2 * s ^ (b + 3) :=
            group_bound hQi (hm i) (t i) (n i) (ht i) (ih i)
    have hsum : H ^ 2 * ((∑ i, ∑ j, n i j) * H) ≤ H ^ 2 * (2 * s ^ (b + 3)) := by
      calc H ^ 2 * ((∑ i, ∑ j, n i j) * H) = (∑ i, ∑ j, n i j) * H ^ 3 := by ring
        _ = ∑ i, (∑ j, n i j) * H ^ 3 := by rw [Finset.sum_mul]
        _ ≤ ∑ _i : Fin g, 2 * s ^ (b + 3) := Finset.sum_le_sum (fun i _ => hG i)
        _ = g * (2 * s ^ (b + 3)) := by simp
        _ ≤ H ^ 2 * (2 * s ^ (b + 3)) := Nat.mul_le_mul_right _ hg
    have hX : (∑ i, ∑ j, n i j) * H ≤ 2 * s ^ (b + 3) :=
      le_of_mul_le_mul_left hsum (pow_pos (by omega) 2)
    have h2 : (∑ i, ∑ j, n i j) * 2 ≤ (∑ i, ∑ j, n i j) * H :=
      Nat.mul_le_mul_left _ hH
    omega
/-- Both kinds of child use the same multiplicity parameter Q = HM/s. -/
theorem child {H Q k M s K z : ℕ} (size : s ≤ k)
    (ratio : Q*s = H*M) (old : Q*K ≤ s) (window : z*H ≤ s) :
    (K*M)*Q ≤ k*M ∧ (z*s)*Q ≤ k*M := by
  constructor
  · rw [show K*M*Q = Q*K*M by ring]
    exact Nat.mul_le_mul_right M (old.trans size)
  · rw [show z*s*Q = z*(Q*s) by ring,ratio,← mul_assoc]
    exact Nat.mul_le_mul_right M (window.trans size)

end Polylog.Work
