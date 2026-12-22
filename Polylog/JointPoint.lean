import Polylog.JointSlack

/-! Test membership of the query alone. When the query is present, even endpoints outside the current domain must be read from its root. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

noncomputable def pointCell (x : Word) :=
  let i := extractPrefix (discardPrefix (discardPrefix x))
  if Agree.absent (pairBits (i,extractPrefix x)) then zeroRow else discardPrefix (target x)

noncomputable def pointCell_machine : PolyComputes pointCell :=
  let i := first (second discardPrefix_computes)
  let a := after (i.pair extractPrefix_computes) Agree.absent_machine
  a.cond (const_computes zeroRow) (second target_machine)

variable {V J : Type} [LinearOrder V] [Fintype V] [DecidableEq J]
    (c : V → Word) (d : J → Word) (A : Form V J)
    (Y : Finset V) (order : List ↥A.I) (T : ↥A.I → Net V)
    (hd : Function.Injective d) (all : ∀ i, i ∈ order)
include hd all

theorem pointCell_eq (p : V × J × V) :
    pointCell (pairBits (listKey d (order.map Subtype.val),duo c (duo d c) p)) =
      row (varKey c) ((manyModel A Y order T).coord p) := by
  obtain ⟨u,i,v⟩ := p
  have key : extractPrefix (discardPrefix (duo c (duo d c) (u,i,v))) = d i := by
    rw [duo,discardPrefix_pairBits,duo,extractPrefix_pairBits]
  rw [pointCell,extractPrefix_pairBits,discardPrefix_pairBits,key]
  by_cases h : i ∈ A.I
  · let t : ↥A.I := ⟨i,h⟩
    have mem : i ∈ order.map Subtype.val := List.mem_map.mpr ⟨t,all t,rfl⟩
    rw [ite_eq_right (mt (absent_key d hd _ i).mp (not_not.mpr mem))]
    have e := target_eq c d hd A Y order T u v t (all t)
    rw [record] at e
    exact (congrArg discardPrefix e).trans (discardPrefix_pairBits ..)
  · have no : i ∉ order.map Subtype.val := by
      intro hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hi
      exact h t.property
    rw [ite_eq_left ((absent_key d hd _ i).mpr no)]
    simp only [manyModel,dite_eq_right h,zeroRow,literal_eq (varKey c)]

theorem pointList_eq (l : List (V × J × V)) :
    walk pointCell (listKey d (order.map Subtype.val)) (listKey (duo c (duo d c)) l) =
      rows (varKey c) (l.map (manyModel A Y order T).coord) := by
  rw [rows,List.map_map]
  exact walk_eq l _ _ (fun p _ => pointCell_eq c d A Y order T hd all p)

end Polylog.Exact.JointBits
