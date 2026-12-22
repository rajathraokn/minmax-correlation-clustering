import Polylog.Base

/-! A two-sample proof of the distinguished-set inequalities. -/
namespace Polylog.Labels

open Finset

/-- disagreement indicator -/
def dis {V : Type*} (f : V → ℕ) (x y : V) : ℚ := if f x = f y then 0 else 1

/-- fraction of pairs in `X × Y` with different labels -/
def frac {V : Type*} (f : V → ℕ) (X Y : Finset V) : ℚ :=
  (∑ x ∈ X, ∑ y ∈ Y, dis f x y) / (X.card * Y.card)

theorem frac_ineq {V : Type*} (f : V → ℕ) (A B : Finset V)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    frac f A B * (1 - frac f A B) ≤ frac f A A + frac f B B := by
  -- pointwise bound for two independent pairs (a,b), (a',b')
  have pt : ∀ a a' b b' : V,
      dis f a b * (1 - dis f a' b') ≤ dis f a a' + dis f b b' := by
    intro a a' b b'
    unfold dis
    split_ifs <;> first | (exfalso; omega) | norm_num
  have H : ∑ a ∈ A, ∑ b ∈ B, ∑ a' ∈ A, ∑ b' ∈ B, dis f a b * (1 - dis f a' b')
      ≤ ∑ a ∈ A, ∑ b ∈ B, ∑ a' ∈ A, ∑ b' ∈ B, (dis f a a' + dis f b b') :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun a' _ =>
      sum_le_sum fun b' _ => pt a a' b b'
  have L : ∑ a ∈ A, ∑ b ∈ B, ∑ a' ∈ A, ∑ b' ∈ B, dis f a b * (1 - dis f a' b')
      = (∑ a ∈ A, ∑ b ∈ B, dis f a b) *
        ((A.card : ℚ) * B.card - ∑ a ∈ A, ∑ b ∈ B, dis f a b) := by
    simp only [← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul,
      mul_one]
  have R : ∑ a ∈ A, ∑ b ∈ B, ∑ a' ∈ A, ∑ b' ∈ B, (dis f a a' + dis f b b')
      = (B.card : ℚ) * B.card * (∑ a ∈ A, ∑ a' ∈ A, dis f a a') +
        (A.card : ℚ) * A.card * (∑ b ∈ B, ∑ b' ∈ B, dis f b b') := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    ring
  rw [L, R] at H
  have hn : (0 : ℚ) < A.card := by exact_mod_cast hA.card_pos
  have hm : (0 : ℚ) < B.card := by exact_mod_cast hB.card_pos
  unfold frac
  field_simp
  linarith only [H]

variable {V : Type} (f : V → ℕ) {A B : Finset V}

theorem frac_box (A B : Finset V) (ha : A.Nonempty) (hb : B.Nonempty) :
    0 ≤ frac f A B ∧ frac f A B ≤ 1 := by
  have hn : (0 : ℚ) < A.card := by exact_mod_cast ha.card_pos
  have hm : (0 : ℚ) < B.card := by exact_mod_cast hb.card_pos
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      by unfold dis; split <;> norm_num) (by positivity)
  · apply (div_le_iff₀ (mul_pos hn hm)).mpr
    calc
      _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, (1:ℚ) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => by unfold dis; split <;> norm_num
      _ = _ := by simp

def score (A B : Finset V) := frac f A B - 100*(frac f A A + frac f B B)
def mass (A B : Finset V) := max (score f A B) 0

theorem lift (ha : A.Nonempty) (hb : B.Nonempty) :
    let m := mass f A B
    score f A B ≤ m ∧ 0 ≤ m ∧ m ≤ 1 ∧
    9/10*m ≤ m*frac f A B ∧ m*(frac f A A + frac f B B) ≤ m/100 := by
  have nn := add_nonneg (frac_box f A A ha ha).1 (frac_box f B B hb hb).1
  have le := (frac_box f A B ha hb).2
  have h := frac_ineq f A B ha hb
  refine ⟨le_max_left ..,le_max_right ..,max_le ?_ (by norm_num),?_⟩
  · unfold score
    linarith
  by_cases pos : 0 < score f A B
  · have eq : mass f A B = score f A B := max_eq_left pos.le
    rw [eq]
    unfold score at pos ⊢
    have big : 9/10 ≤ frac f A B := by
      by_contra! lt
      nlinarith
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right big pos.le]
    · have low : frac f A A + frac f B B ≤ 1/100 := by linarith
      linarith only [mul_le_mul_of_nonneg_left low pos.le]
  · simp [mass,max_eq_right (not_lt.mp pos)]

end Polylog.Labels


