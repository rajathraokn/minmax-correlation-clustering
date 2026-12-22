import Polylog.Marked
import Polylog.Grid

/-! No running maximum is required. At a growth reset the clock can
lose at most one unit of the normalized potential. Count the growth
twice to pay for that loss. -/
namespace Polylog.Motion
open Finset

def potential (Δ b c : ℚ) (m : ℕ) := c/Δ + 200*m/b

theorem increase {Δ b x y : ℚ} {m n : ℕ}
    (pd : 0 < Δ) (pb : 0 < b) (grow : m ≤ n) (loss : x-Δ ≤ y)
    (reset : x+Δ ≤ y ∨ (m:ℚ)+b/100 ≤ n) :
    potential Δ b x m + 1 ≤ potential Δ b y n := by
  have g : (m:ℚ) ≤ n := by exact_mod_cast grow
  unfold potential
  have a : x/Δ ≤ y/Δ+1 := by
    have := div_le_div_of_nonneg_right loss pd.le
    rw [sub_div,div_self pd.ne'] at this
    linarith
  rcases reset with h | h
  · have c := div_le_div_of_nonneg_right h pd.le
    rw [add_div,div_self pd.ne'] at c
    linarith only [c,div_le_div_of_nonneg_right
      (show 200*(m:ℚ) ≤ 200*n by linarith) pb.le]
  · have c := div_le_div_of_nonneg_right (show 200*(m:ℚ)+2*b ≤ 200*n by linarith) pb.le
    rw [add_div,mul_div_cancel_right₀ _ pb.ne'] at c
    linarith only [a,c]

/-- Index the epoch starts, including the first baseline. The bound
depends on the total domain growth and clock span, even with retries. -/
theorem epochs (D : ℕ → ℚ) (M : ℕ → ℕ) {Δ b span : ℚ} (n : ℕ)
    (pd : 0 < Δ) (pb : 0 < b) (length : D n-D 0 ≤ span)
    (grow : ∀ i < n, M i ≤ M (i+1)) (loss : ∀ i < n, D i-Δ ≤ D (i+1))
    (reset : ∀ i < n, D i+Δ ≤ D (i+1) ∨ (M i:ℚ)+b/100 ≤ M (i+1)) :
    (n:ℚ)+1 ≤ 1 + span/Δ + 200*((M n:ℚ)-M 0)/b := by
  have h (i : ℕ) (hi : i ≤ n) :
      potential Δ b (D 0) (M 0) + i ≤ potential Δ b (D i) (M i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have le : i < n := hi
      rw [Nat.cast_succ,← add_assoc]
      exact (add_le_add_left (ih le.le) _).trans
        (increase pd pb (grow _ le) (loss _ le) (reset _ le))
  have a := h n le_rfl
  have d := div_le_div_of_nonneg_right length pd.le
  unfold potential at a
  rw [sub_div] at d
  rw [mul_sub,sub_div]
  linarith only [a,d]

/-- Directly turn a sequence of LP optimizers into the clock hypothesis.
Only earlier systems need to contain the later midpoint. -/
theorem observations {A : Type} (S : Finset A) {m : ℕ} (hm : 0 < m)
    (K : ℕ → Set (A → ℚ)) (f q : ℕ → A → ℚ)
    (optimal : ∀ i, Grid.Opt S m (K i) (fun _ => 0) (f i) (q i))
    (mid : ∀ i j, i ≤ j → (fun a => (f i a+f j a)/2) ∈ K i) :
    ∀ i j, i ≤ j → energy S f i (fun _ => j) ≤
      2*Grid.sq S (f j)-2*Grid.sq S (f i)+4*(S.card*Grid.mesh m) :=
  fun i j le => Grid.movement (optimal i) hm _ (mid i j le)

theorem loss {A : Type} {S : Finset A} {f : ℕ → A → ℚ} {c : ℕ → ℚ} {i j : ℕ}
    {η Δ : ℚ} (h : energy S f i (fun _ => j) ≤ c j-c i+η) (small : η ≤ Δ) :
    c i-Δ ≤ c j := by
  have a : 0 ≤ energy S f i (fun _ => j) := sum_nonneg fun _ _ => sq_nonneg _
  linarith

end Polylog.Motion
