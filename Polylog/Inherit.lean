import Polylog.Levels

/-! A window inherits the clock of the entire joint optimizer.
Its lifetime is inside one joint epoch, so its span is bounded by
the square of the *local* level size. No query count is needed. -/
namespace Polylog.Fund.Tape
open Motion Shared Work Finset
variable {V : Type} (t : Tape V) (A : Scale) (P : Plan V) (F : Frame)

structure Certified : Prop where
  feed : Feed P.G P.B t.Y t.f t.N t.clock t.error
  precise : A.Precise t.error
  span : t.clock t.N - t.clock 0 ≤ 2*(F.M A:ℚ)^2

variable {t A P F} {Z : ℕ → Finset V} {u : ℕ → ℕ} {n : ℕ}

theorem Certified.old (h : t.Certified A P F) (j : ℕ)
    (mono : Monotone u) (last : u n ≤ t.N)
    (grow : ∀ i k, i ≤ k → k ≤ n → Z i ⊆ Z k)
    (sub : ∀ i ≤ n, Z i ⊆ t.Y (u i)) :
    (restrict Z t u n).Certified A P (F.old A j) :=
  ⟨inherit_feed h.feed mono last grow sub,h.precise,
    (sub_le_sub (h.feed.trace.mono _ _ last le_rfl)
      (h.feed.trace.mono 0 _ (Nat.zero_le _) ((mono (Nat.zero_le n)).trans last))).trans h.span⟩

theorem allowance_le {b L s : ℕ} {w : ℚ} (hl : 0 < L)
    (hw : 0 < w) (width : w ≤ 1) (cap : b ≤ s) :
    allowance b w L ≤ 2*(s:ℚ)^2 := by
  have one : (1:ℚ) ≤ L := by exact_mod_cast hl
  have den : (1:ℚ) ≤ 10^10*(L:ℚ)^2 := by nlinarith
  have sqle : (b:ℚ)^2 ≤ (s:ℚ)^2 := by exact_mod_cast Nat.pow_le_pow_left cap 2
  have ww : w^2 ≤ 1 := by nlinarith
  apply (div_le_self (by positivity) den).trans
  exact (mul_le_of_le_one_right (sq_nonneg _) ww).trans
    (sqle.trans (by linarith [sq_nonneg (s:ℚ)]))

variable {J : Type} {B : Form V J} (U : B.Run) (q : J)

def projected (Z : ℕ → Finset V) (u : ℕ → ℕ) (n : ℕ) : Tape V where
  Y := Z
  f i a := U.x (u i) (a.1,q,a.2)
  N := n
  clock i := U.stream.clock (u i)
  error := U.stream.error

variable {U q}

theorem window {j L b : ℕ} {w : ℚ} (h : U.Valid)
    (g : B.G = P.G) (bud : B.B = P.B) (mem : q ∈ B.I)
    (grid : A.Precise U.stream.error)
    (period : Period U.Y U.N b w L U.stream.clock U.stream.error)
    (width : w ≤ 1) (cap : b ≤ F.s A j) (v : F.Valid A) (big : A.H ≤ F.s A j)
    (mono : Monotone u) (last : u n ≤ U.N)
    (grow : ∀ i k, i ≤ k → k ≤ n → Z i ⊆ Z k)
    (sub : ∀ i ≤ n, Z i ⊆ U.Y (u i)) :
    (projected U q Z u n).Certified A P (F.window A j) := by
  have tr := h.checked.trace
  have span := (period.stable (tr.nonneg 0 (Nat.zero_le _))
    (tr.mono 0 U.N (Nat.zero_le _) le_rfl)).1
  have cut := sub_le_sub (tr.mono _ _ last le_rfl)
    (tr.mono 0 _ (Nat.zero_le _) ((mono (Nat.zero_le n)).trans last))
  refine ⟨?_,grid,?_⟩
  · rw [← g,← bud]
    exact Feed.window h mem mono last grow sub
  · rw [(v.fresh big).2.1]
    exact cut.trans (span.le.trans (allowance_le period.hl period.hz width cap))

end Polylog.Fund.Tape
