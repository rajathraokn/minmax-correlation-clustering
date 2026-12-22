import Polylog.BeamState

/-! The exact feasibility tests issued by a model share a common
dimension and height allowance. Account for all calls, including
empty and infeasible problems and all rejected equations. -/
namespace Polylog.Exact.UnitBox
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.Ellipsoid

def BoundedRun (q : Question) (m k e : ℕ) : Prop :=
  rounds q ≤ roundsCap m k e ∧
  ∀ t ≤ rounds q, ∀ i j : Fin (q.cols+2),
    let n := q.cols+2
    let s := Polylog.Exact.Ellipsoid.loop (gridDenominator n (rounds q))
      (inputRows (inputHeight q) q) t (OAI.MetricKMedianRecovery.Ellipsoid.initialState n ((n:ℚ)*(1+1)))
    RationalHeight.Height (s.shape i j) (shapeCap m k e) ∧
      RationalHeight.Height (s.center i) (centerCap m k e)

theorem bounded_run {q : Question} {e : ℕ} (ht : Small q e) : BoundedRun q q.rows q.cols e :=
  ⟨rounds_bound ht,fun _ le i j => state_size ht le i j⟩

theorem total_rounds (qs : List Question) {m k e : ℕ}
    (h : ∀ q ∈ qs, BoundedRun q m k e) :
    (qs.map rounds).sum ≤ qs.length * roundsCap m k e := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun v hv => h v (List.mem_cons_of_mem _ hv))
      (h q (List.mem_cons_self ..)).1

end Polylog.Exact.UnitBox

namespace Polylog.Shared.LP.Model
open Exact
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def questions := (D.logCalls m UnitBox.decideBox).2.map fun c =>
  D.asBox m ((D.integral m).box (D.cap m) c.1 c.2)

theorem questions_encode :
    (D.questions m).map UnitBox.encode = D.transcript m UnitBox.decideBox := by
  rw [questions,List.map_map]
  rfl

theorem ellipsoid_bound {h : ℕ} (ht : D.DenseHeight m h) :
    let n := Fintype.card (D.Col m)
    let r := (D.dataRows m).length
    let e := bitsPerEntry r n h
    let qs := D.questions m
    qs.length ≤ queryLimit r n h ∧
      (∀ q ∈ qs, UnitBox.BoundedRun q (askRows r n) n e) ∧
      (qs.map UnitBox.rounds).sum ≤ queryLimit r n h * UnitBox.roundsCap (askRows r n) n e := by
  let n := Fintype.card (D.Col m)
  let r := (D.dataRows m).length
  let e := bitsPerEntry r n h
  have b := D.logCalls_bound m UnitBox.decideBox ht
  have len : (D.questions m).length ≤ queryLimit r n h := by
    rw [questions,List.length_map]
    exact b.1
  have each (q) (hq : q ∈ D.questions m) : UnitBox.BoundedRun q (askRows r n) n e := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    let Q := (D.integral m).box (D.cap m) c.1 c.2
    have small : UnitBox.Small (D.asBox m Q) e :=
      UnitBox.pack_small _ _ _ (b.2 c hc)
    have run := UnitBox.bounded_run small
    change UnitBox.BoundedRun (D.asBox m Q) (D.queryRows m).length
      (orderKeys (D.dataRows m)).length e at run
    rw [D.queryRows_length,D.key_length] at run
    exact run
  exact ⟨len,each,(UnitBox.total_rounds _ each).trans (Nat.mul_le_mul_right _ len)⟩

end Polylog.Shared.LP.Model
