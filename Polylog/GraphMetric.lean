import Polylog.GraphMean

/-! The three metric conditions are on the current domain. The box
constraints apply to all vertices, including outside that domain. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

def zeroRow := literal (BinaryRational.encode 0)
def oneRow := literal (BinaryRational.encode 1)
def bounds (x : Word) :=
  let i := extractPrefix x
  let a := entry i (discardPrefix x)
  atMost zeroRow a ++ atMost a (mass i)

noncomputable def bounds_machine : PolyComputes bounds :=
  let a := entry_machine extractPrefix_computes discardPrefix_computes
  (atMost_machine (const_computes zeroRow) a).append
    (atMost_machine a (mass_machine extractPrefix_computes))

def diagonal (x : Word) :=
  equal (entry (extractPrefix x) (pairBits (discardPrefix x,discardPrefix x))) zeroRow

noncomputable def diagonal_machine : PolyComputes diagonal :=
  equal_machine (entry_machine extractPrefix_computes
    (discardPrefix_computes.pair discardPrefix_computes)) (const_computes zeroRow)

def reflect (x : Word) :=
  let p := discardPrefix x
  equal (entry (extractPrefix x) p)
    (entry (extractPrefix x) (pairBits (discardPrefix p,extractPrefix p)))

noncomputable def reflect_machine : PolyComputes reflect :=
  equal_machine (entry_machine extractPrefix_computes discardPrefix_computes)
    (entry_machine extractPrefix_computes
      ((second discardPrefix_computes).pair (first discardPrefix_computes)))

def triangle (x : Word) :=
  let i := extractPrefix x
  let a := extractPrefix (discardPrefix x)
  let bc := discardPrefix (discardPrefix x)
  atMost (entry i (pairBits (a,discardPrefix bc)))
    (plus (entry i (pairBits (a,extractPrefix bc))) (entry i bc))

noncomputable def triangle_machine : PolyComputes triangle :=
  let i := extractPrefix_computes
  let a := first discardPrefix_computes
  let bc := second discardPrefix_computes
  atMost_machine (entry_machine i (a.pair (second bc)))
    (plus_machine (entry_machine i (a.pair (first bc))) (entry_machine i bc))

variable {V : Type} (c : V → Word)

theorem bounds_eq (i : ℕ) (u v : V) :
    bounds (pairBits (i.bits,pairBits (c u,c v))) = rows (varKey c)
      (leRow (Aff.lit 0) (Aff.entry i u v) ++ leRow (Aff.entry i u v) (Aff.mass i)) := by
  simp only [bounds,extractPrefix_pairBits,discardPrefix_pairBits,zeroRow,entry_eq c,
    literal_eq (varKey c),mass_eq c,atMost_eq,append_rows]

theorem diagonal_eq (i : ℕ) (u : V) :
    diagonal (pairBits (i.bits,c u)) = rows (varKey c) (eqRow (Aff.entry i u u) (Aff.lit 0)) := by
  rw [diagonal,extractPrefix_pairBits,discardPrefix_pairBits,zeroRow,entry_eq c,
    literal_eq (varKey c),equal_eq]

theorem reflect_eq (i : ℕ) (u v : V) :
    reflect (pairBits (i.bits,pairBits (c u,c v))) =
      rows (varKey c) (eqRow (Aff.entry i u v) (Aff.entry i v u)) := by
  simp only [reflect,extractPrefix_pairBits,discardPrefix_pairBits,entry_eq c,equal_eq]

theorem triangle_eq (i : ℕ) (u v w : V) :
    triangle (pairBits (i.bits,pairBits (c u,pairBits (c v,c w)))) =
      rows (varKey c) (leRow (Aff.entry i u w) ((Aff.entry i u v).add (Aff.entry i v w))) := by
  simp only [triangle,extractPrefix_pairBits,discardPrefix_pairBits,entry_eq c,plus_eq,atMost_eq]

end Polylog.Exact.Compile
