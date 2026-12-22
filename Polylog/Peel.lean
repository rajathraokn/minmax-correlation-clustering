import Polylog.Windows

/-! Replace the search for a point touching the first strip by one
comparison at a common representative of each child piece. -/
namespace Polylog.Windows
variable {V I : Type} (W : Windows V I) (w : List (I × ℕ))

/-- The caller supplies one representative per child cluster.
Only its coordinate matters. -/
def pass (rep : I × ℕ → V → V) (u : V) (a : I × ℕ) :=
  decide (W.y a.1 u < W.left a) ||
    decide (W.y a.1 (rep a u) < W.left a + 3*W.width/2)

def peel (rep : I × ℕ → V → V) (u : V) :=
  W.live w u && w.all (W.pass rep u)

theorem peel_of_below (rep : I × ℕ → V → V) (u : V)
    (low : ∀ a ∈ w, W.y a.1 u < W.left a) : W.peel w rep u = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro a ha
    exact decide_eq_true (by linarith [low a ha,W.pos])
  · apply List.all_eq_true.mpr
    intro a ha
    exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (low a ha)))

theorem peel_of_prefix (rep : I × ℕ → V → V) (u : V)
    (valid : ∀ a ∈ w, a.2 < W.count) (prefixPaid : passCount W.rank u w = 1) :
    W.peel w rep u = true := by
  apply W.peel_of_below w rep u
  intro a ha
  apply (W.rank_le a.1 u (valid a ha)).mp
  unfold passCount at prefixPaid
  split at prefixPaid
  next b => exact of_decide_eq_true (List.all_eq_true.mp b a ha)
  next => contradiction

theorem peel_crossing (rep : I × ℕ → V → V) (u v : V)
    (small : ∀ a ∈ w, ∀ x, W.member w x a = true →
      |W.y a.1 x - W.y a.1 (rep a x)| ≤ W.width/2)
    (hu : W.peel w rep u = true) (hv : W.peel w rep v = false) :
    ∃ a ∈ w, W.y a.1 v - W.y a.1 u ≥ W.width ∨
      W.member w u a = true ∧ W.member w v a = true ∧ rep a u ≠ rep a v := by
  obtain ⟨lu,all⟩ := Bool.and_eq_true_iff.mp hu
  have inside (a) (ha : a ∈ w) : W.y a.1 u < W.left a + 2*W.width := by
    by_cases b : W.y a.1 u < W.left a
    · linarith [W.pos]
    have m : W.member w u a = true := Bool.and_eq_true_iff.mpr ⟨lu,decide_eq_true (not_lt.mp b)⟩
    have low := List.all_eq_true.mp all a ha
    simp only [pass,b,decide_false,Bool.false_or,decide_eq_true_eq] at low
    linarith [(abs_le.mp (small a ha u m)).2]
  by_cases lv : W.live w v = true
  · have bad : ¬ ∀ a ∈ w, W.pass rep v a = true := by
      intro A
      exact Bool.false_ne_true (hv.symm.trans (Bool.and_eq_true_iff.mpr ⟨lv,List.all_eq_true.mpr A⟩))
    push Not at bad
    obtain ⟨a,ha,fail⟩ := bad
    have bounds : W.left a ≤ W.y a.1 v ∧ W.left a + 3*W.width/2 ≤ W.y a.1 (rep a v) := by
      simpa [pass] using fail
    have mv : W.member w v a = true := Bool.and_eq_true_iff.mpr ⟨lv,decide_eq_true bounds.1⟩
    refine ⟨a,ha,?_⟩
    by_cases b : W.y a.1 u < W.left a
    · left
      linarith [bounds.2,(abs_le.mp (small a ha v mv)).1]
    · refine Or.inr ⟨Bool.and_eq_true_iff.mpr ⟨lu,decide_eq_true (not_lt.mp b)⟩,mv,?_⟩
      intro eq
      have low := List.all_eq_true.mp all a ha
      simp only [pass,b,decide_false,Bool.false_or,decide_eq_true_eq,eq] at low
      exact bounds.2.not_gt low
  · unfold live at lv
    rw [List.all_eq_true] at lv
    push Not at lv
    obtain ⟨a,ha,out⟩ := lv
    have out' : W.left a + 3*W.width ≤ W.y a.1 v := by simpa using out
    exact ⟨a,ha,.inl (by linarith [inside a ha])⟩

end Polylog.Windows
