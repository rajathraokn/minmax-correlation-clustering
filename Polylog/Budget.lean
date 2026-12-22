import Polylog.Convex
import Polylog.Guarantee

/-! A budget can be rejected only with an infeasible root certificate.
The search does not assume monotonicity of the solver's decisions. -/
namespace Polylog
namespace Budget
variable {X : Type}

/-- Inclusive bounds. Keep the witness at the upper endpoint. -/
def search (test : ℕ → Option X) : ℕ → ℕ → ℕ → X → ℕ × X
  | 0, _, hi, witness => (hi,witness)
  | fuel+1, lo, hi, witness =>
    if lo < hi then
      let mid := (lo+hi)/2
      match test mid with
      | none => search test fuel (mid+1) hi witness
      | some x => search test fuel lo mid x
    else (hi,witness)

theorem bound {test : ℕ → Option X} (target : ℕ)
    (reject : ∀ k, test k = none → k < target)
    {lo hi fuel : ℕ} (above : lo ≤ target) (short : hi < lo + 2^fuel)
    {w : X} (ok : test hi = some w) :
    let r := search test fuel lo hi w
    test r.1 = some r.2 ∧ r.1 ≤ target := by
  induction fuel generalizing lo hi w with
  | zero =>
    rw [pow_zero] at short
    exact ⟨ok,by rw [search]; dsimp; omega⟩
  | succ n ih =>
    rw [pow_succ] at short
    rw [search]
    split
    next =>
      dsimp only
      cases h : test ((lo+hi)/2) with
      | none =>
        have a := reject _ h
        exact ih (lo := (lo+hi)/2+1) a (by omega) ok
      | some x => exact ih above (by omega) h
    next hn => exact ⟨ok,by dsimp; omega⟩

theorem solve {test : ℕ → Option X} {hi : ℕ} {w : X} (initial : test hi = some w)
    (target : ℕ) (reject : ∀ k, test k = none → k < target) :
    let r := search test (Nat.clog 2 (hi+1)) 0 hi w
    test r.1 = some r.2 ∧ r.1 ≤ target := by
  have short : hi < 0 + 2^Nat.clog 2 (hi+1) := by
    rw [zero_add]
    exact Nat.le_pow_clog (by decide : 1 < 2) _
  exact bound target reject (Nat.zero_le target) short initial

open Shared
variable {V C : Type}

/-- The two results a budget call is allowed to return. -/
structure Solver (G : Graph V) (C : Type) (b : ℕ) (D : ℚ)
    (test : ℕ → Option (V → ℕ)) : Prop where
  accept : ∀ k f, test k = some f → ∃ d, Nonempty (G.Certificate C b (k/D) d f)
  reject : ∀ k, test k = none →
    ∃ K n, Built G (k/D) G.verts K n ∧ ¬∃ d, Root G (k/D) K d

def run (test : ℕ → Option (V → ℕ)) (hi : ℕ) : Option (V → ℕ) :=
  match test hi with
  | none => none
  | some f => some (search test (Nat.clog 2 (hi+1)) 0 hi f).2

theorem Solver.too_small {G : Graph V} {b : ℕ} {D : ℚ}
    {test : ℕ → Option (V → ℕ)} (S : Solver G C b D test) (pd : 0 < D)
    {target : ℕ} {g : V → ℕ} (hg : G.feasible g)
    (low : ∀ u ∈ G.verts, G.load g u ≤ target/D) {k : ℕ} (hk : test k = none) :
    k < target := by
  obtain ⟨K,n,built,empty⟩ := S.reject _ hk
  obtain ⟨u,hu,lt⟩ := safe_reject built empty g hg
  have cmp : (k:ℚ) < target := (div_lt_div_iff_of_pos_right pd).mp (lt.trans_le (low u hu))
  exact_mod_cast cmp

/-- A single output competes with every feasible comparator whose load
bound lies on the given rational grid. Only rejections need a lower bound. -/
theorem compete (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) (D : ℚ) (test : ℕ → Option (V → ℕ)),
      0 < D → Solver G C b D test → ∀ (hi : ℕ) (g₀ : V → ℕ),
      G.feasible g₀ → (∀ u ∈ G.verts, G.load g₀ u ≤ hi/D) →
      ∃ f, run test hi = some f ∧ G.feasible f ∧
        ∀ (target : ℕ) (g : V → ℕ), G.feasible g →
        (∀ u ∈ G.verts, G.load g u ≤ target/D) →
        ∀ u ∈ G.verts, (G.load f u : ℝ) ≤
          2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * ((target:ℝ)/D) := by
  obtain ⟨b,hb,cert⟩ := Graph.certified (C := C) (V := V) ε he
  refine ⟨b,hb,fun G D test pd S hi g₀ hg₀ lo₀ => ?_⟩
  cases h : test hi with
  | none => exact (lt_irrefl hi (S.too_small pd hg₀ lo₀ h)).elim
  | some w =>
    let r := search test (Nat.clog 2 (hi+1)) 0 hi w
    have ok : test r.1 = some r.2 :=
      (solve h hi fun _ => S.too_small pd hg₀ lo₀).1
    obtain ⟨d,⟨c⟩⟩ := S.accept _ _ ok
    obtain ⟨feas,est⟩ := cert _ _ _ _ c
    refine ⟨r.2,by simp [run,h,r],feas,fun t g hg le u hu => ?_⟩
    have cmp : r.1 ≤ t := (solve h t fun _ => S.too_small pd hg le).2
    have e := est u hu
    push_cast at e
    refine e.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact div_le_div_of_nonneg_right (by exact_mod_cast cmp) (by exact_mod_cast pd.le)

end Budget
end Polylog
