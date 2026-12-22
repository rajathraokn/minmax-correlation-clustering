import Polylog.FlatAttempt

/-! One pass over the changing domains and retained lists. The weighted graph and the old metric occur once in the input. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open Fund.Packed (answerWord store batchWord)

variable {I : Type}

theorem indexed (n : ℕ) {α : Type} (f : ℕ → α) :
    (Array.ofFn fun i : Fin (n+1) => f i.val).toList = (List.range (n+1)).map f := by
  rw [Array.toList_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_map,List.length_range]
  · intro i h k
    simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]

theorem batch_eq (l : List I) (n : ℕ) (f : ℕ → Shared.LP.Answer I) :
    batchWord (Fund.Packed.collect l n f) =
      listKey (fun i => answerWord (store l (f i))) (List.range (n+1)) := by
  rw [batchWord,Fund.Packed.collect,Fund.Packed.fields_eq]
  have h := indexed n (fun i => store l (f i))
  rw [h,List.map_map]
  rfl

def expandInput (x : Word) :=
  let env := extractPrefix x
  let row := discardPrefix x
  pack (pack (items env) (context env) (extractPrefix row)) (accum env) (discardPrefix row)

noncomputable def expandInput_machine : PolyComputes expandInput :=
  let e := extractPrefix_computes
  let p := discardPrefix_computes
  let env := pack_computes (after e items_computes) (after e context_computes) (first p)
  pack_computes env (after e accum_computes) (second p)

def series (g : Word → Word) (x : Word) :=
  walk (g ∘ expandInput) (extractPrefix x) (discardPrefix x)

noncomputable def series_machine {g : Word → Word} (h : PolyComputes g) :
    PolyComputes (series g) :=
  walk_machine (expandInput_machine.comp h) extractPrefix_computes discardPrefix_computes

end Polylog.Exact.JointBits
