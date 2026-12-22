import Polylog.Units
import Polylog.Search
import Mathlib.Data.Nat.Find

namespace Polylog.Units
open Shared
variable {V : Type} (G : Graph V)

def optimum (g : V → ℕ) :=
  G.feasible g ∧ ∀ f, G.feasible f → worst G g ≤ worst G f

theorem attained_minimum (feas : ∃ g, G.feasible g) : ∃ g, optimum G g := by
  classical
  have targets : ∃ m : ℕ, ∃ f, G.feasible f ∧ target G f = m := by
    obtain ⟨f,h⟩ := feas
    exact ⟨_,f,h,rfl⟩
  obtain ⟨g,hg,e⟩ := Nat.find_spec targets
  refine ⟨g,hg,fun f hf => div_le_div_of_nonneg_right ?_ (pos G).le⟩
  exact Nat.cast_le.mpr (e.le.trans (Nat.find_min' targets ⟨f,hf,rfl⟩))

variable [DecidableEq V]

theorem approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) (test : ℕ → Option (V → ℕ)),
      Fund.Solver G b (den G) test → (∃ g, G.feasible g) →
      ∃ f g, Budget.run test (hi G) = some f ∧ G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨b,hb,solver⟩ := Fund.compete (V := V) ε he
  refine ⟨b,hb,fun H test S feas => ?_⟩
  obtain ⟨g,good⟩ := attained_minimum H feas
  obtain ⟨f,out,safe,le⟩ := solver H _ test (pos H) S (hi H) g good.1 (start H g)
  refine ⟨f,g,out,safe,good,?_⟩
  rcases H.verts.eq_empty_or_nonempty with emp|ne
  · simp [worst,target,emp]
  obtain ⟨u,hu,eq⟩ := attained H f ne
  rw [eq]
  have est := le (target H g) g good.1 (load_le H g) u hu
  simpa only [worst,Rat.cast_div,Rat.cast_natCast] using est

end Polylog.Units
