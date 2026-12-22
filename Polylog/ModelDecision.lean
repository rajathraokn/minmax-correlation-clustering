import Polylog.Height
import Polylog.MatrixSolve
import Polylog.Instance

/-! Exact root and joint optimization with no solver premise.
This interface is independent of the choice of a minimizing solution. -/
namespace Polylog.Shared.LP
open Finset Grid
variable {V I J : Type} [DecidableEq I]

def Decision (S : Finset I) (m : ℕ) (K : Set (I → ℚ)) :
    Option ((I → ℚ) × (I → ℚ)) → Prop
  | none => ¬ K.Nonempty
  | some (x,q) => Opt S m K (fun _ => 0) x q

namespace Model
variable (D : Model V I) (m : ℕ)

theorem nonnegative (z : Memory V) (hz : sat z (D.build m)) : 0 ≤ Aff.eval z D.price := by
  rw [objective]
  exact sum_nonneg ((D.sat_iff z m).mp hz).2.nonneg

def output (z : Memory V) := (D.point z,D.slack z)

theorem correct {K : Set (I → ℚ)} (p : Projects D.active K D.rows D.value)
    {r : Option (Memory V)} (ok : Result (D.build m) D.price r) :
    Decision D.active m K (r.map D.output) := by
  cases r with
  | some z => exact recover p ok
  | none =>
    intro h
    obtain ⟨z,hz⟩ := (feasibility p m).mp h
    exact ok z hz

end Model
end Polylog.Shared.LP

namespace Polylog.Shared.LP.Model
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I)
def DenseHeight (m h : ℕ) :=
  let L := retainPrice (D.build m) D.price
  (∀ i : Fin L.length, Height h (rhs L i) ∧ ∀ v, Height h (matrix L i v)) ∧
  Height h D.price.constant ∧ ∀ v, Height h (coefficient v D.price.terms)

end Polylog.Shared.LP.Model
