import Polylog.KeyLookup

namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

variable {V : Type} [LinearOrder V] (c : V → Word)

theorem span2 {f : Word → Word} {ctx : Word} (s t : Finset V) (out : V → V → Rows V)
    (ok : ∀ i j, f (pairBits (ctx,pairBits (c i,c j))) = rows (varKey c) (out i j)) :
    collect f ctx (cross (setKey c s) (setKey c t)) =
      rows (varKey c) (each s fun i => each t (out i)) := by
  rw [setKey,setKey,cross_eq]
  have h := collect_eq (f := f) (c := ctx) (s.sort.product t.sort) (duo c c) (row (varKey c))
    (fun p => out p.1 p.2) (fun p _ => ok p.1 p.2)
  simpa only [listKey,List.product,List.flatMap_assoc,List.flatMap_map,rows,each] using h

theorem span3 {f : Word → Word} {ctx : Word} (s t u : Finset V)
    (out : V → V → V → Rows V)
    (ok : ∀ i j k, f (pairBits (ctx,pairBits (c i,pairBits (c j,c k)))) =
      rows (varKey c) (out i j k)) :
    collect f ctx (cross (setKey c s) (cross (setKey c t) (setKey c u))) =
      rows (varKey c) (each s fun i => each t fun j => each u (out i j)) := by
  simp only [setKey,cross_eq]
  have h := collect_eq (f := f) (c := ctx) (s.sort.product (t.sort.product u.sort))
    (duo c (duo c c)) (row (varKey c))
    (fun p => out p.1 p.2.1 p.2.2) (fun p _ => ok p.1 p.2.1 p.2.2)
  simpa only [listKey,List.product,List.flatMap_assoc,List.flatMap_map,rows,each] using h

noncomputable def card (u : Word) :=
  BinaryRational.natWords (UnaryResources.lengthBits (Unary.count u))

noncomputable def card_machine : PolyComputes card :=
  let proof := after (after Unary.count_machine UnaryResources.lengthBits_computes)
    BinaryRational.natWords_computes
  proof

theorem card_eq (s : Finset V) :
    card (setKey c s) = BinaryRational.encode (s.card:ℚ) := by
  rw [card,setKey,listKey,Unary.count_eq,UnaryResources.lengthBits_eq,
    BinaryRational.natWords_bits,List.length_replicate,List.length_map,Finset.length_sort]

end Polylog.Exact.Compile
