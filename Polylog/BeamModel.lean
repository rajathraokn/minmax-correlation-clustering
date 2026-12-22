import Polylog.BeamCache
import Polylog.BirdSolve

namespace Polylog.Exact.UnitBox
open OAI.MetricKMedianRecovery.Ellipsoid

def decideBox := Polylog.Exact.Ellipsoid.checkBox

theorem decideBox_correct (q : Question) : decideBox q = true ↔ Feasible q := by
  rw [decideBox,Polylog.Exact.Ellipsoid.checkBox_eq]
  simpa only [Feasible,Nat.cast_one] using boundedIntegerDecide_correct q.coeff q.rhs 1

end Polylog.Exact.UnitBox

namespace Polylog.Shared.LP
open Exact
variable {V I J : Type}
namespace Model
variable [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def ellipsoid := D.runBox m UnitBox.decideBox

theorem ellipsoid_spec {K : Set (I → ℚ)} (p : Projects D.active K D.rows D.value) :
    Decision D.active m K (D.ellipsoid m) :=
  D.runBox_spec m _ p UnitBox.decideBox_correct

end Model

variable [LinearOrder V] [Fintype V]
attribute [local irreducible] Model.ellipsoid Decision

theorem ellipsoid_main (G : Graph V) [DecidableRel G.hard] (B : ℚ) (T : Net V) (m : ℕ) :
    Decision (G.verts ×ˢ G.verts) m
      {x | Root G B (T.model G B G.verts) (fun u v => x (u,v))}
      ((mainModel G B T).ellipsoid m) := by
  rw [← main_active G B T]
  exact Model.ellipsoid_spec _ m (main_exact G B T)

theorem ellipsoid_many [DecidableEq J] (A : Form V J) (Y : Finset V)
    (order : List ↥A.I) (T : ↥A.I → Net V) (m : ℕ)
    (all : ∀ i, i ∈ order) (nn : 0 ≤ A.E)
    (ok : ∀ i, Built A.G A.B Y ((T i).model A.G A.B Y) (T i).size) :
    Decision (Y ×ˢ (A.I ×ˢ Y)) m (A.space Y (fun i => (T i).model A.G A.B Y))
      ((manyModel A Y order T).ellipsoid m) := by
  rw [← many_active A Y order T all]
  exact Model.ellipsoid_spec _ m (many_exact A Y order T all nn ok)

end Polylog.Shared.LP
