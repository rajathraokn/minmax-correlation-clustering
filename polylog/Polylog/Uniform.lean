import Polylog.Semantic

namespace Polylog.Fund
open Work Shared Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (b k : ℕ)

noncomputable def referenceStore := Lookup.atBudget G b k (Lookup.pick G b k)

theorem reference_local (sz : 0 < G.verts.card) (pos : 0 < b) :
    (referenceStore G b k).Local G b k :=
  Provider.checked G b k _ (Registry.checked G b k _ (Notebook.checked G b k _
    (Lookup.checked G b k _ (lookup_complete G b k sz pos))))

/-- This counts interrupted and successful passes of one budget trial.
The cost of computing a pass remains a separate question. -/
theorem reference_passes (sz : 0 < G.verts.card) (pos : 0 < b) :
    let C := referenceStore G b k
    ∃ n ≤ (16*G.verts.card^2)^(28*(2^b+150)+5), ∃ D,
      drive (C.driver G b k).step n (C.driver G b k).start = some D ∧ D.Valid G b k :=
  Store.pass_bound _ _ _ _ (reference_local G b k sz pos) sz pos

theorem reference_solver (sz : 0 < G.verts.card) (pos : 0 < b) :
    Solver G b (den G) (Package.test G b (fun j => (referenceStore G b j).package G b j)) :=
  Package.solver G b _ (fun j => Store.package_valid _ _ _ _ (reference_local G b j sz pos) sz pos)

end Polylog.Fund

/-! Choose the scale exponent before the ambient vertex type. The
budget comparison only needs one witness, the attained optimum.
In particular, no division by the optimum is necessary. -/
namespace Polylog.Fund
open Work Shared Polylog.Units
variable {V : Type}

theorem Solver.optimal_trial [DecidableEq V] {G : Graph V} {b : ℕ} {test : ℕ → Option (V → ℕ)}
    (S : Solver G b (den G) test) {g : V → ℕ} (hg : G.feasible g) :
    ∃ f k, Budget.run test (hi G) = some f ∧ k ≤ target G g ∧
      ∃ bn : 0 ≤ (k:ℚ)/den G, Success (settings G b bn) f := by
  have bad (k : ℕ) (no : test k = none) : k < target G g := by
    obtain ⟨K,n,built,empty⟩ := S.reject k no
    obtain ⟨u,hu,lt⟩ := safe_reject built empty g hg
    have cmp : (k:ℚ) < target G g :=
      (div_lt_div_iff_of_pos_right (pos G)).mp (lt.trans_le (load_le G g u hu))
    exact_mod_cast cmp
  cases top : test (hi G) with
  | none => exact ((Units.upper G g).not_gt (bad _ top)).elim
  | some w =>
    obtain ⟨ok,le⟩ := Budget.solve top _ bad
    refine ⟨_,_,?_,le,S.accept _ _ ok⟩
    simp [Budget.run,top]

theorem uniform_approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (V : Type) [LinearOrder V] [Fintype V]
      (G : Graph V) [DecidableRel G.hard], (∃ g, G.feasible g) →
      ∃ f g, referenceSolve G b = some f ∧ G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨b,hb,sc⟩ := Graph.scale ε he
  refine ⟨b,hb,?_⟩
  intro W _ _ G _ feasible
  by_cases zero : G.verts.card = 0
  · have emp := Finset.card_eq_zero.mp zero
    refine ⟨fun _ => 0,fun _ => 0,?_⟩
    simp [referenceSolve,Store.solve,emp,Graph.feasible,optimum,worst,target]
  have hn := Nat.pos_of_ne_zero zero
  obtain ⟨g,good⟩ := attained_minimum G feasible
  obtain ⟨f,k,out,le,bn,cert⟩ := (reference_solver G b hn hb).optimal_trial good.1
  have size : 2*G.verts.card ≤ 2^Graph.level G.verts.card := Nat.le_pow_clog (by decide) _
  obtain ⟨feas,est⟩ := cert.bound size
  refine ⟨f,g,?_,feas,good,?_⟩
  · unfold referenceSolve Store.solve
    rw [ite_eq_right zero]
    exact out
  obtain ⟨u,hu,eq⟩ := attained G f (Finset.card_pos.mp hn)
  have hL : 1 ≤ Graph.level G.verts.card := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have factor : ((settings G b bn).factor : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) :=
    (Nat.cast_le.mpr (settings G b bn).compare).trans (sc _ hL)
  have grid : (k:ℚ)/den G ≤ worst G g :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (pos G).le
  rw [eq]
  have row : (G.load f u : ℝ) ≤ ((settings G b bn).factor:ℝ)*(((k:ℚ)/den G:ℚ):ℝ) := by
    exact_mod_cast est u hu
  exact row.trans (mul_le_mul factor (by exact_mod_cast grid)
    (by exact_mod_cast bn) (by positivity))

end Polylog.Fund
