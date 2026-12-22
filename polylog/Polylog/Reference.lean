import Polylog.BeamModel

/-! Both clustering LPs use the exact rational ellipsoid implementation. -/
namespace Polylog.Shared.LP
open Finset Grid
variable {V I J : Type} [DecidableEq I]

namespace Model
variable (D : Model V I) (m : ℕ)
variable [DecidableEq V]

def run := D.ellipsoid m

theorem run_spec {K : Set (I → ℚ)} (p : Projects D.active K D.rows D.value) :
    Decision D.active m K (D.run m) :=
  D.ellipsoid_spec m p

theorem run_on (S : Finset I) (K : Set (I → ℚ)) (eq : D.active = S)
    (p : Projects D.active K D.rows D.value) : Decision S m K (D.run m) := by
  subst S
  exact D.run_spec m p

end Model

variable [LinearOrder V] [Fintype V]

attribute [local irreducible] Model.run Decision

theorem main_decision (G : Graph V) [DecidableRel G.hard] (B : ℚ) (T : Net V) (m : ℕ) :
    Decision (G.verts ×ˢ G.verts) m
      {x | Root G B (T.model G B G.verts) (fun u v => x (u,v))}
      ((mainModel G B T).run m) := by
  refine Model.run_on (mainModel G B T) m _ _ (main_active G B T) ?_
  exact main_exact G B T

theorem many_decision [DecidableEq J] (A : Form V J) (Y : Finset V)
    (order : List ↥A.I) (T : ↥A.I → Net V) (m : ℕ)
    (all : ∀ i, i ∈ order) (nn : 0 ≤ A.E)
    (ok : ∀ i, Built A.G A.B Y ((T i).model A.G A.B Y) (T i).size) :
    Decision (Y ×ˢ (A.I ×ˢ Y)) m (A.space Y (fun i => (T i).model A.G A.B Y))
      ((manyModel A Y order T).run m) := by
  rw [← many_active A Y order T all]
  apply Model.run_spec
  exact many_exact A Y order T all nn ok

end Polylog.Shared.LP
