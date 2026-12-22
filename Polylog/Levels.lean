import Polylog.Sheet
import Polylog.Trim

/-! No supplied epoch bounds, joint success hypotheses or joint paths
of optimizers. The input describes changes to the retained forests. -/
namespace Polylog.Fund.Sheet
open Anchor Shared Shared.LP Work Motion Finset
variable {V : Type} [LinearOrder V] {D : Sheet V} {A : Scale} {r : Request V} {P : Plan V}
    (h : D.Ready A r P)

def base (j : ℕ) := (D.schedule A r).seed h.align.params.params j

def Paths : Prop :=
  ∀ j, D.active A r j → ∀ u ∈ (base h j).pairs ((D.schedule A r).scene r j),
    let U := D.raw A r j
    Net.Path P.G P.B U.N U.Y (fun i => U.forest i u)

include h

omit [LinearOrder V] in
theorem Ready.price (j : ℕ) : P.denom * (base h j).width = 1 := by
  have e : P.denom = 12*(A.P:ℚ) := by
    have hl : A.L = P.L := h.align.levels
    have hj : A.J = P.J := h.align.depth
    unfold Plan.denom Plan.R Scale.P Scale.R
    rw [hl,hj]
    push_cast
    ring
  rw [e]
  have fit := (base h j).fit
  change 12*(base h j).width*(A.P:ℚ) = 1 at fit
  exact (by rw [mul_right_comm]; exact fit)

omit [LinearOrder V] in
theorem Ready.wide (j : ℕ) : 1 ≤ (base h j).width*A.Z :=
  width_range (A := A) h.align.levels.symm h.align.depth.symm (h.price j)

theorem Ready.limit (j : ℕ) (a : D.active A r j) :
    ((D.schedule A r).scene r j).Y.card ≤ 2^A.L := by
  have eq : ((D.schedule A r).scene r j).Y = r.Y := (h.current j a).last
  have lev : A.L = P.L := h.align.levels
  rw [eq,lev]
  exact (card_le_card h.align.vertices).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h.align.globalSize)

theorem Ready.family (paths : Paths h) (j : ℕ) (a : D.active A r j) :
    let U := D.raw A r j
    Family ((base h j).form (h.scene j a)) U.Y
      (U.nets (base h j) ((D.schedule A r).scene r j)) U.N := by
  refine ⟨?_,fun u => paths j a u.val u.property⟩
  intro i hi
  exact (h.current j a).feed.grows i (i+1) (Nat.le_succ i) hi

variable [Fintype V]

def selected (j : ℕ) :=
  if a : D.active A r j then (D.raw A r j).trim (base h j) (h.scene j a) A.L
  else D.raw A r j

def source : Schedule.Source (D.schedule A r) r P := ⟨h.align,h.current,selected h⟩

def input : Input P r := ⟨D.schedule A r,source h⟩

attribute [local irreducible] Model.run

theorem Ready.sound (paths : Paths h) : (source h).Sound := by
  intro j a
  change (selected h j).Sound (base h j) (h.scene j a) P.L
  have lev : A.L = P.L := h.align.levels
  rw [selected,dite_eq_left (show D.active A r j from a),← lev]
  exact Samples.trim_sound h.align.params.params (h.wide j) (h.family paths j a)
    rfl (Subset.refl _) rfl (h.limit j a)

theorem Ready.failed {j : ℕ} (a : D.active A r j)
    (no : (selected h j).answer (base h j) (h.scene j a) = none) :
    (D.raw A r j).answer (base h j) (h.scene j a) = none := by
  rw [selected,dite_eq_left a,Samples.last_answer] at no
  exact no

end Polylog.Fund.Sheet
