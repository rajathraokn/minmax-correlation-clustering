import Polylog.Settlement

/-! Bisection with a finite, locally checked extraction program at each
accepted budget. Construction of the solver remains an obligation. -/
namespace Polylog.Fund
open Shared Budget
variable {V : Type} [DecidableEq V]

def settings (G : Graph V) (b : ℕ) {B : ℚ} (bn : 0 ≤ B) : Plan V :=
  ⟨G,B,Graph.level G.verts.card,Graph.depth b (Graph.level G.verts.card),bn⟩

structure Solver (G : Graph V) (b : ℕ) (D : ℚ) (test : ℕ → Option (V → ℕ)) : Prop where
  accept : ∀ k f, test k = some f → ∃ bn : 0 ≤ (k:ℚ)/D, Success (settings G b bn) f
  reject : ∀ k, test k = none →
    ∃ K n, Built G (k/D) G.verts K n ∧ ¬∃ d, Root G (k/D) K d

theorem compete (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) (D : ℚ) (test : ℕ → Option (V → ℕ)),
      0 < D → Solver G b D test → ∀ (hi : ℕ) (g₀ : V → ℕ),
      G.feasible g₀ → (∀ u ∈ G.verts, G.load g₀ u ≤ hi/D) →
      ∃ f, Budget.run test hi = some f ∧ G.feasible f ∧
        ∀ (target : ℕ) (g : V → ℕ), G.feasible g →
        (∀ u ∈ G.verts, G.load g u ≤ target/D) →
        ∀ u ∈ G.verts, (G.load f u : ℝ) ≤
          2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * ((target:ℝ)/D) := by
  obtain ⟨b,hb,sc⟩ := Graph.scale ε he
  refine ⟨b,hb,fun G D test pd S hi g₀ hg₀ lo₀ => ?_⟩
  have bad (t : ℕ) (g : V → ℕ) (hg : G.feasible g)
      (low : ∀ u ∈ G.verts, G.load g u ≤ t/D) (k) (hk : test k = none) : k < t := by
    obtain ⟨K,n,built,empty⟩ := S.reject _ hk
    obtain ⟨u,hu,lt⟩ := safe_reject built empty g hg
    have cmp : (k:ℚ) < t := (div_lt_div_iff_of_pos_right pd).mp (lt.trans_le (low u hu))
    exact_mod_cast cmp
  cases h : test hi with
  | none => exact (lt_irrefl hi (bad hi g₀ hg₀ lo₀ _ h)).elim
  | some w =>
    let r := search test (Nat.clog 2 (hi+1)) 0 hi w
    have ok : test r.1 = some r.2 := (solve h hi (bad hi g₀ hg₀ lo₀)).1
    obtain ⟨bn,cert⟩ := S.accept _ _ ok
    have size : 2*G.verts.card ≤ 2^Graph.level G.verts.card := Nat.le_pow_clog (by decide) _
    obtain ⟨feas,est⟩ := cert.bound size
    refine ⟨r.2,by simp [Budget.run,h,r],feas,fun t g hg le u hu => ?_⟩
    have cmp : r.1 ≤ t := (solve h t (bad t g hg le)).2
    have hn := Finset.card_pos.mpr (show G.verts.Nonempty from ⟨u,hu⟩)
    have hL : 1 ≤ Graph.level G.verts.card := Nat.clog_pos (by decide : 1 < 2) (by omega)
    have e : (G.load r.2 u : ℝ) ≤
        ((settings G b bn).factor : ℝ)*((r.1:ℝ)/D) := by
      exact_mod_cast est u hu
    have bound : ((settings G b bn).factor:ℝ) ≤
        2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) :=
      (Nat.cast_le.mpr (settings G b bn).compare).trans (sc _ hL)
    exact e.trans (mul_le_mul bound
      (div_le_div_of_nonneg_right (by exact_mod_cast cmp) (by exact_mod_cast pd.le))
      (by positivity) (by positivity))

end Polylog.Fund

