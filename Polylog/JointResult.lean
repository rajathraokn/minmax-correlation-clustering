import Polylog.JointSolver

/-! Preserve the distinction between an infeasible answer and a feasible answer to the empty list. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open Fund.Packed (answerWord store arrayWord vector)

def combine (a b : Word) : Word :=
  if decide (a = []) then [false] else true :: pairBits (a.tail,b.tail)

noncomputable def combine_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => combine (f x) (g x)) :=
  let ab := (after a WordOperations.tail_computes).pair (after b WordOperations.tail_computes)
  (after a isEmpty_computes).cond (const_computes [false]) (prepend true ab)

variable {I : Type}

theorem vector_eq (l : List I) (f : I → ℚ) :
    arrayWord (Fund.Packed.vector l f).data = RationalArray.encode (l.map f) := by
  simp only [Fund.Packed.vector,arrayWord,List.toList_toArray,Fund.Packed.fields_eq]
  rfl

theorem combine_eq (l : List I) (z : Option ((I → ℚ) × (I → ℚ))) :
    combine (Model.vectorCode (z.map fun p => l.map p.1))
      (Model.vectorCode (z.map fun p => l.map p.2)) = answerWord (store l z) := by
  cases z with
  | none => rfl
  | some p =>
    simp only [store,Option.map_some,answerWord,vector_eq]
    rfl

end Polylog.Exact.JointBits
