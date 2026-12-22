import Polylog.Compile
import Polylog.Optimum

/-! A budget oracle need only return frozen instructions, with
no labels, trajectory of calls or accounting data in its output. -/
namespace Polylog.Fund.Machine
open Shared Polylog.Units
variable {V : Type} [DecidableEq V] {M : Machine V} {P : Plan V}

def extract (P : Plan V) (M : Machine V) := ((M.record P P.G.verts).run initial).1

structure Ready (P : Plan V) (M : Machine V) : Prop where
  valid : M.Valid P
  sub : P.G.verts ⊆ M.T.Y
  depth : M.T.m = P.J
  target : M.τ = 1/2
  child : M.Children P
  root : ∃ K n, Built P.G P.B P.G.verts K n ∧ Root P.G P.B K M.T.d

theorem Ready.success (h : Ready P M) : Success P (extract P M) := by
  obtain ⟨K,n,built,root⟩ := h.root
  have prog := h.valid.compile h.sub h.child
  rw [h.depth,h.target] at prog
  exact ⟨_,K,n,M.T.d,built,root,prog,rfl⟩

def plan (G : Graph V) (b k : ℕ) :=
  settings G b (show 0 ≤ (k:ℚ)/den G from div_nonneg (Nat.cast_nonneg _) (Units.pos G).le)

def evaluate (G : Graph V) (b : ℕ) (oracle : ℕ → Option (Machine V)) (k : ℕ) :=
  (oracle k).map (extract (plan G b k))

structure Oracle (G : Graph V) (b : ℕ) (oracle : ℕ → Option (Machine V)) : Prop where
  yes : ∀ k M, oracle k = some M → Ready (plan G b k) M
  no : ∀ k, oracle k = none →
    ∃ K n, Built G (k/den G) G.verts K n ∧ ¬∃ d, Root G (k/den G) K d

theorem Oracle.solver {G : Graph V} {b : ℕ} {oracle : ℕ → Option (Machine V)}
    (h : Oracle G b oracle) : Solver G b (den G) (evaluate G b oracle) := by
  constructor
  · intro k f hf
    obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp hf
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Units.pos G).le,(h.yes _ _ hm).success⟩
  · intro k none
    exact h.no k (by simpa [evaluate] using none)

theorem approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) (oracle : ℕ → Option (Machine V)),
      Oracle G b oracle → (∃ g, G.feasible g) →
      ∃ f g, Budget.run (evaluate G b oracle) (hi G) = some f ∧ G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨b,hb,claim⟩ := Units.approximation (V := V) ε he
  exact ⟨b,hb,fun G _ valid => claim G _ valid.solver⟩

end Polylog.Fund.Machine

