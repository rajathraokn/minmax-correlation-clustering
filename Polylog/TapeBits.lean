import Polylog.ClockBits
import Polylog.SavedVisit

/-! All prices and matrix entries on a reached path have the same
bound, regardless of the path length or which time is queried. -/
namespace Polylog.Fund.Compute.Good
open Exact Work Shared Shared.LP Sheet Finset Motion
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k q : ℕ} {L : EventLog V} {x : RootPoint V}
    (good : Good G b k L) (input : Units.InputHeight G q)
    (full : G.verts = univ) (budget : k ≤ Units.hi G)

attribute [local irreducible] Model.run jointAnswer Samples.offset

include good input full budget

theorem first_bound (run : EventLog.Running G b k L x) :
    run.visit.data.tape.Bounded
      (tapeBits (chooseScale G.verts.card b) (Fintype.card V) (Units.endDigits G q)) := by
  let A := chooseScale G.verts.card b
  let n := Fintype.card V
  have dim : Fintype.card (V × V) ≤ axesBound n := by
    rw [Fintype.card_prod]
    exact Nat.le_add_right ..
  have bound := good.root_bits input full budget
  apply tape_bound
  · exact fun i p => (bound i p).1
  · exact fun i => clock_bound (bound i) (G.verts ×ˢ G.verts) dim
  · let U := (Origin.run G b k L.seed).stream G (k / Units.den G)
    apply error_bound (choose_valid good.size good.positive) U rfl
    change G.verts.card * G.verts.card ≤ axesBound n
    exact (Nat.mul_le_mul (card_le_univ _) (card_le_univ _)).trans (Nat.le_add_right ..)

variable {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (path : Track G b k L x a r u)
include path

theorem window_bound {j : ℕ} (live : u.data.active (chooseScale G.verts.card b) r j)
    (w : Window u.ready j) :
    (w.tape live).Bounded
      (tapeBits (chooseScale G.verts.card b) (Fintype.card V) (Units.endDigits G q)) := by
  let n := Fintype.card V
  let T := base u.ready j
  let S := selected u.ready j
  let W := T.form (u.ready.scene j live)
  have dim : Fintype.card (V × (V × V) × V) ≤ axesBound n := by
    simp only [Fintype.card_prod]
    exact Nat.le_add_left ..
  have bound := good.selected_bits input full budget path live
  apply tape_bound
  · exact fun i p => (bound i (p.1,(w.pair live).val,p.2)).1
  · exact fun i => clock_bound (bound i) (S.Y i ×ˢ (W.I ×ˢ S.Y i)) dim
  · let U := (solved u.ready live).stream
    have grid : U.m = (chooseScale G.verts.card b).meshSize := by
      change (selected u.ready j).grid = _
      rw [selected,dite_eq_left live]
      rfl
    apply error_bound (choose_valid good.size good.positive) U grid
    change (S.Y S.N).card * (W.I.card * (S.Y S.N).card) ≤ axesBound n
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod] at dim
    have le : W.I.card ≤ Fintype.card V * Fintype.card V := by
      rw [← Fintype.card_prod]
      exact card_le_univ _
    exact (Nat.mul_le_mul (card_le_univ _) (Nat.mul_le_mul le (card_le_univ _))).trans dim

theorem tape_bits :
    u.data.tape.Bounded
      (tapeBits (chooseScale G.verts.card b) (Fintype.card V) (Units.endDigits G q)) := by
  induction path with
  | root init => exact good.first_bound input full budget init
  | @step a r s t u v prev c ih =>
    cases c with
    | @old j live _ _ _ =>
      have view : (u.data.view (chooseScale G.verts.card b) r j).Bounded _ := ih.cut _
      exact view.restrict (oldSets u.ready live) (shift u.ready live) (Sheet.finish u.ready (j := j))
    | @window j live w _ _ _ => exact good.window_bound input full budget prev live w

theorem stored_bits :
    u.snapshot.saved.tape.Bounded
      (tapeBits (chooseScale G.verts.card b) (Fintype.card V) (Units.endDigits G q)) := by
  rw [Visit.snapshot]
  dsimp only
  rw [Packed.capture_eq path.stopped]
  exact good.tape_bits input full budget path

end Polylog.Fund.Compute.Good
