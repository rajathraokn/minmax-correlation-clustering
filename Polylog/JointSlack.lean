import Polylog.JointSpare

/-! Read slacks in arbitrary order. A query may be active even though a particular choice of endpoints is absent from the objective. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

noncomputable def slackCell (x : Word) :=
  let ids := extractPrefix x
  let i := discardPrefix x
  if Agree.absent (pairBits (i,ids)) then
    variableRow (true :: pairBits (lastSlot ids,[]))
  else extra i

noncomputable def slackCell_machine : PolyComputes slackCell :=
  let ids := extractPrefix_computes
  let i := discardPrefix_computes
  let test := after (i.pair ids) Agree.absent_machine
  let spare := prepend true ((after ids lastSlot_machine).pair (const_computes []))
  test.cond (after spare variableRow_machine) (after i extra_machine)

variable {V I : Type} [DecidableEq I] (D : Model V I) (c : V → Word) (d : I → Word)
    (hd : Function.Injective d)
include hd

theorem slackCell_eq (i : I) :
    slackCell (pairBits (listKey d D.order,d i)) =
      row (tag D (varKey c) d) (D.q i) := by
  rw [slackCell,extractPrefix_pairBits,discardPrefix_pairBits]
  by_cases h : i ∈ D.order
  · rw [ite_eq_right (mt (absent_key d hd D.order i).mp (not_not.mpr h)),extra_eq D _ d i h]
  · rw [ite_eq_left ((absent_key d hd D.order i).mpr h),lastSlot_eq]
    exact missing_eq D (varKey c) d i h

theorem slackList_eq (l : List I) :
    walk slackCell (listKey d D.order) (listKey d l) =
      rows (tag D (varKey c) d) (l.map D.q) := by
  rw [rows,List.map_map]
  exact walk_eq l d _ (fun i _ => slackCell_eq D c d hd i)

end Polylog.Exact.JointBits
