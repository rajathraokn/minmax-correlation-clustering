import Polylog.Blueprint
import Polylog.Reference
import Polylog.Size

/-! No optimization, rejection or local task oracle. The remaining
input is the retained forest and a compatible family of frozen
observations for each budget. Constructing them is a separate step. -/
namespace Polylog.Exact
open Shared.LP
variable {I : Type} [DecidableEq I]

theorem visit_length (l : List I) (R : List (Row I)) :
    (visit l R).length = (R.length+1)^l.length := by
  induction l generalizing R with
  | nil => simp [visit]
  | cons i l ih =>
    rw [visit,List.length_cons,pow_succ']
    have len : (options R).length = R.length+1 := rfl
    conv => rhs; lhs; rw [← len]
    apply flat_size
    intro f
    rw [List.length_map,ih,List.length_map]

end Polylog.Exact

namespace Polylog.Fund
open Shared Shared.LP Polylog.Units
variable {V : Type} [LinearOrder V] [Fintype V]

structure Package (V : Type) where
  tree : Net V
  grid : ℕ
  data : Blueprint V

namespace Package
variable (G : Graph V) [DecidableRel G.hard] (b k : ℕ) (D : Package V)

def rootRun := (mainModel G (k / den G) D.tree).run D.grid

structure Valid : Prop where
  built : Built G (k / den G) G.verts (D.tree.model G (k / den G) G.verts) D.tree.size
  pages : ∀ x q, D.rootRun G k = some (x,q) →
    Blueprint.Checked (Machine.plan G b k) D.data (Machine.plan G b k).J
      G.verts (fun u v => x (u,v)) (1/2)

def test (cache : ℕ → Package V) (j : ℕ) :=
  ((cache j).rootRun G j).map (fun _ => Blueprint.extract (Machine.plan G b j) (cache j).data)

attribute [local irreducible] Model.run Decision

theorem decide_root :
    Decision (G.verts ×ˢ G.verts) D.grid
      {x | Root G (k/den G) (D.tree.model G (k/den G) G.verts) (fun u v => x (u,v))}
      (D.rootRun G k) := main_decision ..

theorem solver (cache : ℕ → Package V) (ok : ∀ j, (cache j).Valid G b j) :
    Solver G b (den G) (test G b cache) := by
  constructor
  · intro j f hf
    obtain ⟨⟨x,q⟩,run,rfl⟩ := Option.map_eq_some_iff.mp hf
    have h := (cache j).decide_root G j
    rw [run] at h
    unfold Decision at h
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Units.pos G).le,
      Blueprint.success (ok j).built h.mem ((ok j).pages x q run)⟩
  · intro j hj
    have run : (cache j).rootRun G j = none := by simpa [test] using hj
    have h := (cache j).decide_root G j
    rw [run] at h
    refine ⟨_,_,(ok j).built,?_⟩
    rintro ⟨d,hd⟩
    unfold Decision at h
    exact h ⟨fun i => d i.1 i.2,hd⟩

omit [DecidableRel G.hard] in
theorem approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (H : Graph V) [DecidableRel H.hard] (cache : ℕ → Package V),
      (∀ j, (cache j).Valid H b j) → (∃ g, H.feasible g) →
      ∃ f g, Budget.run (test H b cache) (hi H) = some f ∧ H.feasible f ∧ optimum H g ∧
        (worst H f : ℝ) ≤ 2^98 * (Graph.level H.verts.card : ℝ)^(3+ε) * (worst H g : ℝ) := by
  obtain ⟨b,hb,claim⟩ := Units.approximation (V := V) ε he
  exact ⟨b,hb,fun H _ cache valid => claim H _ (solver H b cache valid)⟩

end Package
end Polylog.Fund
