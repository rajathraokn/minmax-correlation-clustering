import Polylog.MachineRecover
import Polylog.SlotModel

/-! A column of the selected equality system consists of fixed entries
replaced by zeros wherever the final answer bit is false. Use the same
mask for every column and for the right side. -/
namespace Polylog.Exact.Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Fund.Packed

structure Columns where
  cols : List (List Choice)
  rhs : List Choice

namespace Columns
def encode (p : Columns) := pairBits (WordList.encode (p.cols.map cells),cells p.rhs)
def colArgs (x : Word) := pairBits (extractPrefix x,extractPrefix (discardPrefix x))
def rhsArgs (x : Word) := pairBits (extractPrefix x,discardPrefix (discardPrefix x))
def assemble (x : Word) := pairBits (WordList.mapWith pick (colArgs x),pick (rhsArgs x))

attribute [local irreducible] pick WordList.mapWith pairBits

noncomputable def col_machine : PolyComputes colArgs :=
  extractPrefix_computes.pair (discardPrefix_computes.comp extractPrefix_computes)

noncomputable def rhs_machine : PolyComputes rhsArgs :=
  extractPrefix_computes.pair (discardPrefix_computes.comp discardPrefix_computes)

noncomputable def assemble_machine : PolyComputes assemble :=
  PolyComputes.pair (f := WordList.mapWith pick ∘ colArgs) (g := pick ∘ rhsArgs)
    (col_machine.comp (WordList.mapWith_computes pick_machine)) (rhs_machine.comp pick_machine)

def material (bs : List Bool) (l : List Choice) := WordList.encode (l.map (chosen bs))

theorem assemble_eq (p : Columns) (bs : List Bool) :
    assemble (pairBits (code bs,p.encode)) =
      pairBits (WordList.encode (p.cols.map (material bs)),material bs p.rhs) := by
  simp only [assemble,colArgs,rhsArgs,encode,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.mapWith_encode,List.map_map,Function.comp_def,pick_eq,material]
  rfl

variable {R : Type} [DecidableEq R] {m : ℕ} (d : Fin m ≃ R) (pos : R → ℕ)

def switches (a : R → ℤ) := List.ofFn fun i : Fin m =>
  (⟨pos (d i),rational (a (d i)),rational 0⟩ : Choice)

theorem material_eq (bs : List Bool) (s : Finset R)
    (h : ∀ i, i ∈ s ↔ enabled bs (pos i) = true) (a : R → ℤ) :
    material bs (switches d pos a) =
      RationalMatrix.rowEncode (fun i => ((if d i ∈ s then a (d i) else 0 : ℤ):ℚ)) := by
  rw [material,switches,List.map_ofFn,RationalMatrix.rowEncode_eq]
  apply congrArg WordList.encode
  apply congrArg List.ofFn
  funext i
  by_cases ok : d i ∈ s
  · simp [chosen,ok,(h _).mp ok,rational_eq]
  · have no := mt (h _).mpr ok
    simp [chosen,ok,no,rational_eq]

end Columns
end Polylog.Exact.Votes
