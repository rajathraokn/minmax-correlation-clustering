import Polylog.Load
import Polylog.Rate

/-! Conditional approximation guarantee for a frozen execution.
The remaining construction problem is to produce a certificate from
the graph and the budget using the adaptive LP search. -/
namespace Polylog.Graph
open Finset
variable {V C : Type}

def level (n : ℕ) := Nat.clog 2 (2*n)
def depth (b L : ℕ) := Nat.clog (2^b) (2*L)
def price (L J : ℕ) := 128*(2^24)^J * (4800*L*4^J)^2

theorem scalar {L : ℕ} (hL : 1 ≤ L) (J : ℕ) :
    factor (price L J) (4^J) L J ≤ 2^34 * L^3 * (2^(30*J)*(J+1)^2) := by
  let z := L^3 * (2^(30*J)*(J+1)^2)
  have hz : 0 < z := by unfold z; positivity
  have pow : (4^J)^3 * (2^24)^J = 2^(30*J) := by
    rw [← pow_mul,mul_comm J 3,pow_mul,← mul_pow,pow_mul (2:ℕ) 30]
    norm_num
  have j : 1+(J+1)^2 ≤ 2*(J+1)^2 := by
    have : 0 < (J+1)^2 := by positivity
    omega
  unfold factor
  calc
    _ ≤ 2+price L J*(4^J*(2*L)*(2*(J+1)^2)) := by gcongr; omega
    _ = 2+11796480000*z := by unfold z price; rw [← pow]; ring
    _ ≤ 2^34*z := by omega
    _ = _ := by unfold z; ring

theorem scale (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ L : ℕ, 1 ≤ L →
      let J := depth b L
      (factor (price L J) (4^J) L J : ℝ) ≤ 2^98*(L:ℝ)^(3+ε) := by
  obtain ⟨b,hb,h⟩ := clog_rpow_bound ε hε
  refine ⟨b,hb,fun L hL => ?_⟩
  let J := depth b L
  have a : (factor (price L J) (4^J) L J : ℝ) ≤
      2^34 * (L:ℝ)^3 * (2^(30*J)*((J:ℝ)+1)^2) := by exact_mod_cast scalar hL J
  refine a.trans (le_trans (mul_le_mul_of_nonneg_left (h L hL) (by positivity)) ?_)
  rw [Real.rpow_add (by positivity : 0 < (L:ℝ)),Real.rpow_ofNat]
  exact le_of_eq (by ring)

structure Certificate (G : Graph V) (C : Type) (b : ℕ) (B : ℚ)
    (d : V → V → ℚ) (f : V → ℕ) where
  budget : 0 ≤ B
  box : ∀ u ∈ G.verts, ∀ v ∈ G.verts, 0 ≤ d u v ∧ d u v ≤ 1
  root : ∀ u ∈ G.verts, G.cost d u ≤ B
  separated : ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.hard u v → d u v = 1
  diameter : ∀ u ∈ G.verts, ∀ v ∈ G.verts, f u = f v → d u v < 1/2
  trace : ∀ u ∈ G.verts,
    let L := level G.verts.card
    let J := depth b L
    G.Trace C u f B (price L J) (4^J) L J

/-- Uniform in the input, the weights, the guessed budget and the run.
This statement deliberately requires a certificate of extraction. -/
theorem certified (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) (B : ℚ) (d : V → V → ℚ) (f : V → ℕ),
      G.Certificate C b B d f → G.feasible f ∧
        ∀ u ∈ G.verts, (G.load f u : ℝ) ≤
          2^98 * (level G.verts.card : ℝ)^(3+ε) * (B:ℝ) := by
  obtain ⟨b,hb,sc⟩ := scale ε hε
  refine ⟨b,hb,fun G B d f cert => ⟨?_,?_⟩⟩
  · intro u hu v hv hard eq
    linarith [cert.separated u hu v hv hard,cert.diameter u hu v hv eq]
  · intro u hu
    let L := level G.verts.card
    let J := depth b L
    have hn := card_pos.mpr (show G.verts.Nonempty from ⟨u,hu⟩)
    have hL : 1 ≤ L := Nat.clog_pos (by decide : 1 < 2) (by omega)
    have size : 2*G.verts.card ≤ 2^L := Nat.le_pow_clog (by decide) _
    have bound := (cert.trace u hu).bound (by positivity) size cert.budget d
      (cert.box u hu) (cert.diameter u hu) (cert.root u hu)
    have a : (G.load f u : ℝ) ≤ (factor (price L J) (4^J) L J : ℝ)*B := by
      exact_mod_cast bound
    exact a.trans (mul_le_mul_of_nonneg_right (sc L hL) (by exact_mod_cast cert.budget))

end Polylog.Graph

