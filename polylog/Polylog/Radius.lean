import Polylog.Base
import Mathlib.Data.Nat.Log

/-! The search for a pivot radius needs no logarithms. A failed trial
strictly increases a bounded index. Scales smaller than one can use
zero, since a ball always contains its center. -/
namespace Polylog.Radius

/-- Last admissible capacity in a prefix, with fallback to the root. -/
def pick (s : ℕ → ℕ) (pop : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => if 8*pop ≤ s (l+1) then l+1 else pick s pop l

theorem pick_le (s : ℕ → ℕ) (pop l : ℕ) : pick s pop l ≤ l := by
  induction l with
  | zero => simp [pick]
  | succ l ih => rw [pick]; split <;> omega

theorem pick_valid (s : ℕ → ℕ) (pop l : ℕ) :
    pick s pop l = 0 ∨ 8*pop ≤ s (pick s pop l) := by
  induction l with
  | zero => exact Or.inl rfl
  | succ l ih => rw [pick]; split <;> simp_all

theorem pick_max (s : ℕ → ℕ) (pop l i : ℕ) (hi : i ≤ l)
    (ok : 8*pop ≤ s i) : i ≤ pick s pop l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [pick]
    split
    · exact hi
    next bad =>
      apply ih
      by_contra! h
      rw [show i = l+1 by omega] at ok
      exact bad ok

variable (s m : ℕ → ℕ) (J : ℕ)
def index (j : ℕ) := pick s (m j) J
def test (j : ℕ) := s (index s m J j + 1) ≤ 1024*m (j+1)
instance (j) : Decidable (test s m J j) := by unfold test; infer_instance

/-- At most J+1 candidate radii. -/
def scan : ℕ → ℕ → ℕ
  | 0, j => j
  | k+1, j => if test s m J j then j else scan k (j+1)

theorem advance (last : s (J+1) = 0) (j : ℕ) (bad : ¬test s m J j) :
    index s m J j + 1 ≤ index s m J (j+1) := by
  have b := pick_le s (m j) J
  change index s m J j ≤ J at b
  unfold test at bad
  have lt : index s m J j < J := by
    by_contra! h
    rw [show index s m J j = J by omega,last] at bad
    omega
  exact pick_max _ _ _ _ lt (by omega)

theorem scan_valid (last : s (J+1) = 0) {k j : ℕ} (depth : j ≤ index s m J j)
    (fuel : J ≤ k+j) :
    let a := scan s m J k j
    j ≤ a ∧ a ≤ index s m J a ∧ test s m J a := by
  induction k generalizing j with
  | zero =>
    refine ⟨le_rfl,depth,?_⟩
    change test s m J j
    by_contra bad
    have := advance s m J last j bad
    have ub : index s m J (j+1) ≤ J := pick_le _ _ _
    omega
  | succ k ih =>
    rw [scan]
    split
    next ok => exact ⟨le_rfl,depth,ok⟩
    next bad =>
      have step := advance s m J last j bad
      obtain ⟨a,b,c⟩ := ih (j := j+1) (by omega) (by omega)
      exact ⟨Nat.le_of_succ_le a,b,c⟩

theorem select (last : s (J+1) = 0) :
    let j := scan s m J J 0
    let l := index s m J j
    j ≤ l ∧ l ≤ J ∧ (l = 0 ∨ 8*m j ≤ s l) ∧ s (l+1) ≤ 1024*m (j+1) := by
  obtain ⟨_,depth,good⟩ := scan_valid s m J last (j := 0) (k := J) (Nat.zero_le _) (by omega)
  exact ⟨depth,pick_le _ _ _,pick_valid _ _ _,good⟩

end Polylog.Radius
