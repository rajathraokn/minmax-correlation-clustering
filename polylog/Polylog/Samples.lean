import Polylog.Recipe
import Polylog.Repair
import Polylog.Compact

/-! A joint level is computed from its history of forests. A table
is formed only on success. A failure identifies the exact packet
that can be installed in the supplier. -/
namespace Polylog.Fund
open Anchor Shared Shared.LP Motion Work Finset
variable {V : Type} [LinearOrder V]

namespace Schedule
variable (D : Schedule V) (params : D.scale.Valid) (j : ℕ)
include params

def seed : Table V where
  N := 0
  K := D.s (j+1)
  s := D.s j
  H := D.scale.H
  slots := D.scale.P
  width := 1/(12*(D.scale.P:ℚ))
  pos := by
    have := params.hl
    unfold Scale.P Scale.R
    positivity
  fit := by
    have := params.hl
    have nonzero : (D.scale.P:ℚ) ≠ 0 := by unfold Scale.P Scale.R; positivity
    field_simp
  t₀ _ _ := 0
  t _ _ := 0
  path _ _ := 0

omit [LinearOrder V] in
theorem seed_width : (D.seed params j).width ≤ 1 := by
  have pos : 0 < D.scale.P := by have := params.hl; unfold Scale.P Scale.R; positivity
  have one : (1:ℚ) ≤ D.scale.P := by exact_mod_cast (show 1 ≤ D.scale.P from pos)
  change 1/(12*(D.scale.P:ℚ)) ≤ 1
  apply div_le_self (by norm_num)
  linarith

end Schedule

structure Samples (V : Type) where
  N : ℕ
  grid : ℕ
  Y : ℕ → Finset V
  forest : ℕ → V × V → Net V

namespace Samples
variable [Fintype V] {F : Scene V} {G : Graph V} {B : ℚ}
    (S : Samples V) (A : Table V) (p : F.Valid G B)

def nets (F : Scene V) (i : ℕ) (u : A.PairId F) := S.forest i u.val

def run := jointHistory (A.form p) S.Y (S.nets A F) S.N (A.pairOrder F) S.grid
def answer := A.attempt p (S.Y S.N) (S.nets A F S.N) S.grid

def freeze : Table V :=
  let U := S.run A p
  { A with
    N := S.N
    path := U.x
    t₀ := (A.form p).shared (U.x 0)
    t := (A.form p).shared (U.x S.N) }

def build : Option (Table V) :=
  if (S.answer A p).isSome then some ((S.freeze A p).compact F) else none

structure Sound (L : ℕ) : Prop where
  pos : 0 < S.grid
  path : Family (A.form p) S.Y (S.nets A F) S.N
  start : F.Y₀ ⊆ S.Y 0
  last : F.Y = S.Y S.N
  epoch : (S.answer A p).isSome = true →
    Period S.Y S.N (Quota.threshold A.K) A.width L (S.run A p).stream.clock
      (S.run A p).stream.error

attribute [local irreducible] Model.run
variable {S A p} {L : ℕ} (h : S.Sound A p L)
include h

theorem Sound.run_valid (yes : (S.answer A p).isSome = true) : (S.run A p).Valid := by
  have nn : 0 ≤ (A.form p).E := by
    change 0 ≤ F.radius/4096
    have := p.pos
    unfold Scene.radius
    positivity
  exact joint_history (A.form p) S.Y (S.nets A F) S.N (A.pairOrder F) S.grid
    h.pos nn (A.covers p) h.path yes

theorem Sound.frozen (yes : (S.answer A p).isSome = true)
    (moved : F.Motion) (quota : A.H*A.K ≤ A.s) (width : A.width ≤ 1)
    (mark : F.b = Quota.threshold A.K) : (S.freeze A p).Valid F G B :=
  (S.freeze A p).of_optimizers p (S.run A p) (h.run_valid yes)
    h.start h.last (h.epoch yes) moved quota width mark rfl rfl rfl rfl

theorem Sound.install (no : S.build A p = none) {W : Finset V} (parent : Net V)
    (grow : S.Y S.N ⊆ W) :
    S.answer A p = none ∧
      Net.Step G B W parent W (A.repair p (S.Y S.N) (S.nets A F S.N) parent) := by
  refine ⟨?_,A.repair_step p _ _ _ (h.start.trans (h.path.inclusion (Nat.zero_le _) le_rfl))
    grow (fun i => (h.path.path i).legal le_rfl)⟩
  simpa [build] using no

end Samples
end Polylog.Fund
