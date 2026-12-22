import Polylog.Last

namespace Polylog.Shared.LP
open Finset Form
variable {V J : Type} (A : Form V J) (D : ℕ → Finset V)
    (T : ℕ → ↥A.I → Net V) (N : ℕ)

/-- Domain growth is separate from the per-query paths because the
query set can be empty. -/
structure Family : Prop where
  grows : ∀ i < N, D i ⊆ D (i+1)
  path : ∀ k, Net.Path A.G A.B N D (fun i => T i k)

variable {A D T N}
theorem Family.inclusion (h : Family A D T N) {i j : ℕ}
    (le : i ≤ j) (endTime : j ≤ N) : D i ⊆ D j := by
  induction j, le using Nat.le_induction with
  | base => exact Subset.refl _
  | succ k _ ih =>
    exact (ih (Nat.le_of_succ_le endTime)).trans (h.grows _ endTime)

attribute [local irreducible] Model.run Decision
variable [LinearOrder V] [Fintype V] [DecidableEq J] (A D T N)
    (order : List ↥A.I) (m : ℕ)

def jointAnswer (i : ℕ) := (manyModel A (D i) order (T i)).run m

def jointHistory : Form.Run A where
  N := N
  m := m
  Y := D
  n i k := (T i k).size
  K i k := (T i k).model A.G A.B (D i)
  x i := (result (jointAnswer A D T order m i)).1
  q i := (result (jointAnswer A D T order m i)).2

theorem joint_history (pos : 0 < m) (nn : 0 ≤ A.E)
    (all : ∀ i, i ∈ order) (path : Family A D T N)
    (live : (jointAnswer A D T order m N).isSome = true) :
    (jointHistory A D T N order m).Valid := by
  have built (i) (hi : i ≤ N) (k) := (path.path k).legal hi
  have keep (i j) (le : i ≤ j) (endTime : j ≤ N) (k) :=
    ((path.path k).between le endTime).keep 1
  refine ⟨pos,fun _ _ le e => path.inclusion le e,built,keep,?_⟩
  intro i hi
  obtain ⟨x,hx⟩ := (many_decision A (D N) order (T N) m all nn (built N le_rfl)).live.mp live
  exact (many_decision A (D i) order (T i) m all nn (built i hi)).optimal
    ⟨x,Form.nested (path.inclusion hi le_rfl) (keep i N hi le_rfl) hx⟩

end Polylog.Shared.LP
