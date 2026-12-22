import Polylog.TangentWord

namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
variable {V I : Type} [DecidableEq I] (D : Model V I)
    (k : Var V → Word) (d : I → Word)

def record (i : I) := pairBits (d i,row k (D.coord i))

def cell (w : Word) := pairBits (false :: true :: w,BinaryRational.encode 1)
noncomputable def cell_machine : PolyComputes cell :=
  (prepend false (WordOperations.prefix_computes true)).pair (const_computes _)

theorem cell_eq (i : I) (h : i ∈ D.order) :
    cell (d i) = term (tag D k d) (1,.mass (slot 1 (D.order.idxOf i))) := by
  rw [cell,term,epigraph D k d i h]

def extra (w : Word) :=
  pairBits (WordList.cons (cell w) [],BinaryRational.encode 0)

noncomputable def extra_machine : PolyComputes extra :=
  (WordList.cons_computes cell_machine (const_computes [])).pair (const_computes _)

theorem extra_eq (i : I) (h : i ∈ D.order) :
    extra (d i) = row (tag D k d) (D.q i) := by
  rw [extra,cell_eq D k d i h]
  rfl

def expandOne (x : Word) :=
  pairBits (renameRow baseVar (discardPrefix (discardPrefix x)),
    extra (extractPrefix (discardPrefix x)))

noncomputable def expandOne_machine : PolyComputes expandOne :=
  (after (second discardPrefix_computes) (renameRow_machine baseVar_machine)).pair
    (after (first discardPrefix_computes) extra_machine)

theorem expandOne_eq (i : I) (h : i ∈ D.order) :
    expandOne (pairBits ([],record D k d i)) = couple D (tag D k d) i := by
  have act (v : Var V) : tag D k d (v.move (slot 0)) = baseVar (k v) := lifted D k d v
  rw [expandOne,discardPrefix_pairBits,record,discardPrefix_pairBits,extractPrefix_pairBits,
    renameRow_eq act,extra_eq D k d i h,couple]

def paired (w : Word) := walk expandOne [] w

noncomputable def paired_machine : PolyComputes paired :=
  walk_machine expandOne_machine (const_computes []) id_computes

theorem paired_eq :
    paired (WordList.encode (D.order.map (record D k d))) =
      WordList.encode (D.order.map (couple D (tag D k d))) :=
  walk_eq D.order (record D k d) (couple D (tag D k d)) (expandOne_eq D k d)

end Polylog.Exact.Compile
