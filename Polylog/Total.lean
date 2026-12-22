import Polylog.Attempt

/-! No optimization call is required for an empty input. In that case
L=0 and there is no positive width with the prescribed denominator. -/
namespace Polylog.Fund.Machine
open Work Polylog.Units
variable {V S : Type} [DecidableEq V]

def runAll (G : Graph V) (b : ℕ) (D : ℕ → Driver S (Option (Machine V))) :=
  if G.verts.card = 0 then some (fun _ : V => 0)
  else
    let A := chooseScale G.verts.card b
    Budget.run (evaluate G b (prepare (fun k => (D k).engine A))) (hi G)

theorem complete_inputs (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) (D : ℕ → Driver S (Option (Machine V))),
      (0 < G.verts.card → ∀ k, (D k).Valid (chooseScale G.verts.card b) (Verdict G b k)) →
      (∃ g, G.feasible g) →
      ∃ f g, runAll G b D = some f ∧ G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨b,hb,h⟩ := sweep_approximation (V := V) (R := Route) (S := S) ε he
  refine ⟨b,hb,?_⟩
  intro G D cert feasible
  by_cases zero : G.verts.card = 0
  · have emp := Finset.card_eq_zero.mp zero
    refine ⟨fun _ => 0,fun _ => 0,?_⟩
    simp [runAll,emp,Graph.feasible,optimum,worst,target]
  · unfold runAll
    rw [ite_eq_right zero]
    exact h G _ (fun k => (cert (Nat.pos_of_ne_zero zero) k).checked) feasible

end Polylog.Fund.Machine
