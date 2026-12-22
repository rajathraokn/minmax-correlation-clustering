import Polylog.Address
import Polylog.Frozen

/-! Termination of repeated sweeps follows from conditions on a
single pass and the cache. An exhausted loop cannot count as a
rejection of the budget. -/
namespace Polylog.Fund.Machine
open Work Shared Polylog.Units
variable {V R S : Type} [DecidableEq V] [DecidableEq R]
    {G : Graph V} {b : ℕ}

def Verdict (G : Graph V) (b k : ℕ) : Option (Machine V) → Prop
  | some M => Ready (plan G b k) M
  | none => ∃ K n, Built G (k/den G) G.verts K n ∧ ¬∃ d, Root G (k/den G) K d

abbrev Pass (V S R : Type) := Engine S (Option (Machine V)) R

def prepare (E : ℕ → Pass V S R) (k : ℕ) := (E k).run.join

theorem prepared {E : ℕ → Pass V S R}
    (h : ∀ k, (E k).Valid (Verdict G b k)) : Oracle G b (prepare E) := by
  have main (k) : Verdict G b k (prepare E k) := by
    obtain ⟨o,eq,ok⟩ := (h k).done
    unfold prepare
    rw [eq]
    exact ok
  constructor
  · intro k M eq
    have := main k
    rw [eq] at this
    exact this
  · intro k eq
    have := main k
    rw [eq] at this
    exact this

theorem sweep_approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) (E : ℕ → Pass V S R),
      (∀ k, (E k).Valid (Verdict G b k)) → (∃ g, G.feasible g) →
      ∃ f g, Budget.run (evaluate G b (prepare E)) (hi G) = some f ∧ G.feasible f ∧
        optimum G g ∧ (worst G f : ℝ) ≤
          2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨b,hb,claim⟩ := approximation (V := V) ε he
  exact ⟨b,hb,fun G _ valid => claim G _ (prepared valid)⟩

end Polylog.Fund.Machine
