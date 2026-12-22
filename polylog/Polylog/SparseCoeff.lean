import Polylog.SparseKeys

/-! No assumption that the terms have distinct variables. Each
coordinate is obtained by a masked sum, including all duplicates. -/
namespace Polylog.Exact.SparseBits
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
attribute [local irreducible] WordList.mapWith WordList.Fold.run
open Fund.Packed
variable {V : Type} [DecidableEq V] (k : Var V → Word) (inj : Function.Injective k)

def select (x : Word) :=
  if Agree.test (pairBits (name x,extractPrefix x)) then discardPrefix (discardPrefix x)
  else BinaryRational.encode 0

noncomputable def select_machine : PolyComputes select :=
  ((name_machine.pair extractPrefix_computes).comp Agree.machine).cond
    (discardPrefix_computes.comp discardPrefix_computes) (const_computes _)

include inj in
theorem select_eq (v : Var V) (a : ℚ × Var V) :
    select (pairBits (k v,term k a)) = BinaryRational.encode (if a.2 = v then a.1 else 0) := by
  rw [select,name,term,extractPrefix_pairBits,discardPrefix_pairBits,extractPrefix_pairBits,
    Agree.pair,discardPrefix_pairBits]
  by_cases h : a.2 = v <;> simp [inj.eq_iff,h]

noncomputable def masked (x : Word) := Numeric.sumWords (WordList.mapWith select x)

noncomputable def masked_machine : PolyComputes masked :=
  (WordList.mapWith_computes select_machine).comp Numeric.sum_machine

include inj in
theorem masked_eq (v : Var V) (l : List (ℚ × Var V)) :
    masked (pairBits (k v,terms k l)) = BinaryRational.encode (coefficient v l) := by
  rw [masked,terms,WordList.mapWith_encode,coefficient]
  simp only [List.map_map,Function.comp_def,select_eq k inj]
  have h := Numeric.sum_correct (l.map fun a => if a.2 = v then a.1 else 0)
  rw [Numeric.scalars,List.map_map] at h
  exact h

noncomputable def readCoeff (x : Word) := masked (pairBits (discardPrefix x,extractPrefix x))
noncomputable def readCoeff_machine : PolyComputes readCoeff :=
  (discardPrefix_computes.pair extractPrefix_computes).comp masked_machine

noncomputable def expand (x : Word) := WordList.mapWith readCoeff (pairBits (name x,extractPrefix x))

noncomputable def expand_machine : PolyComputes expand :=
  (name_machine.pair extractPrefix_computes).comp (WordList.mapWith_computes readCoeff_machine)

include inj in
theorem expand_eq (vs : List (Var V)) (r : Aff V) :
    expand (pairBits (WordList.encode (vs.map k),row k r)) =
      WordList.encode (vs.map fun v => BinaryRational.encode (coefficient v r.terms)) := by
  simp only [expand,name,row,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.mapWith_encode,List.map_map,Function.comp_def,readCoeff,masked_eq k inj]

end Polylog.Exact.SparseBits
