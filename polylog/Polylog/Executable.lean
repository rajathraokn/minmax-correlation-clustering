import Polylog.LogDriver

namespace Polylog.Fund
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b : ℕ)

/-- Evaluated on a single event log per budget. The LP decisions use
the ellipsoid routine. The end-to-end running time is a separate obligation. -/
def solve (pos : 0 < b) : Option (V → ℕ) :=
  if empty : G.verts.card = 0 then some (fun _ => 0)
  else
    let tables (k : ℕ) := (Compute.packageAt G b k (Nat.pos_of_ne_zero empty) pos).val
    Budget.run (Package.test G b tables) (hi G)

attribute [local irreducible] Shared.LP.Model.run Reader.walk Lookup.pick Store.step

theorem solve_eq (pos : 0 < b) : solve G b pos = referenceSolve G b := by
  unfold solve referenceSolve Store.solve
  by_cases empty : G.verts.card = 0
  · rw [dite_eq_left empty,ite_eq_left empty]
  rw [dite_eq_right empty,ite_eq_right empty]
  let tables (k : ℕ) := (Compute.packageAt G b k (Nat.pos_of_ne_zero empty) pos).val
  have eq : tables = fun k => (referenceStore G b k).package G b k := by
    funext k
    exact (Compute.packageAt G b k (Nat.pos_of_ne_zero empty) pos).property.symm
  exact congrArg (fun t => Budget.run (Package.test G b t) (hi G)) eq

theorem executable_approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, ∃ pos : 0 < b, ∀ (V : Type) [LinearOrder V] [Fintype V]
      (G : Graph V) [DecidableRel G.hard], (∃ g, G.feasible g) →
      ∃ f g, solve G b pos = some f ∧ G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨b,hb,ratio⟩ := uniform_approximation ε he
  refine ⟨b,hb,?_⟩
  intro W _ _ H _ feasible
  rw [solve_eq]
  exact ratio W H feasible

end Polylog.Fund
