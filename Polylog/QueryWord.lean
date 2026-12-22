import Polylog.PriceWord

namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
variable {V I : Type} [DecidableEq I] (D : Model V I) (k : Var V → Word)

def forms (w : Word) := walk SparseBits.name [] w ++
    walk (discardPrefix ∘ discardPrefix) [] w

noncomputable def forms_machine : PolyComputes forms :=
  (walk_machine SparseBits.name_machine (const_computes []) id_computes).append
    (walk_machine (discardPrefix_computes.comp discardPrefix_computes) (const_computes []) id_computes)

theorem forms_eq :
    forms (WordList.encode (D.order.map (couple D k))) = rows k (D.forms D.order) := by
  simp only [forms,walk,SparseBits.name,couple,rows,Model.forms,WordList.mapWith_encode,
    List.map_map,Function.comp_def,extractPrefix_pairBits,discardPrefix_pairBits,List.map_append,
    WordList.encode_append]

def raw (k : Var V → Word) (d : I → Word) (D : Model V I) (m : ℕ) :=
  WordList.Fold.pack (rows k D.rows) (WordList.encode (D.order.map (record D k d)))
    (List.replicate m true)

open WordList.Fold

noncomputable def constraints (x : Word) := renameRows baseVar (items x) ++
  tangents (accum x) (paired (context x))

noncomputable def constraints_machine : PolyComputes constraints :=
  (after items_computes (renameRows_machine baseVar_machine)).append
    (tangents_machine accum_computes (after context_computes paired_machine))

variable (d : I → Word)

theorem constraints_eq (m : ℕ) :
    constraints (raw k d D m) = rows (tag D k d) (D.build m) := by
  have act (v : Var V) : tag D k d (v.move (slot 0)) = baseVar (k v) := lifted D k d v
  rw [constraints,raw,items_pack,accum_pack,context_pack,renameRows_eq act,paired_eq,tangents_eq]
  simp only [Model.build,rows,List.map_append,WordList.encode_append]

noncomputable def request (x : Word) :=
  pairBits (pairBits (constraints x,price (context x)),forms (paired (context x)))

noncomputable def request_machine : PolyComputes request :=
  (constraints_machine.pair (after context_computes price_machine)).pair
    (after (after context_computes paired_machine) forms_machine)

theorem request_eq [DecidableEq V] (hd : Function.Injective d) (m : ℕ) :
    request (raw k d D m) =
      SparseBits.withRows (Model.packedProblem (D,m)) (tag D k d) (D.forms D.order) := by
  have c : context (raw k d D m) = WordList.encode (D.order.map (record D k d)) :=
    context_pack ..
  rw [request,constraints_eq,c,price_eq D k d hd,paired_eq,forms_eq]
  rfl

end Polylog.Exact.Compile
