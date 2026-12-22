import Polylog.CoordinatePair

/-! The objective lists each epigraph variable exactly once, in the
order of its last occurrence. The coefficients are all one. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
variable {V I : Type} [DecidableEq I] (D : Model V I)
    (k : Var V → Word) (d : I → Word)

def identifiers (w : Word) := walk SparseBits.name [] w

noncomputable def identifiers_machine : PolyComputes identifiers :=
  walk_machine SparseBits.name_machine (const_computes []) id_computes

omit [DecidableEq I] in
theorem identifiers_eq :
    identifiers (WordList.encode (D.order.map (record D k d))) =
      WordList.encode (D.order.map d) := by
  refine walk_eq D.order (record D k d) d (fun i _ => ?_)
  rw [SparseBits.name,discardPrefix_pairBits,record,extractPrefix_pairBits]

def objective (w : Word) :=
  pairBits (walk (cell ∘ discardPrefix) [] w,BinaryRational.encode 0)

noncomputable def objective_machine : PolyComputes objective :=
  (walk_machine (discardPrefix_computes.comp cell_machine) (const_computes []) id_computes).pair
    (const_computes _)

theorem sum_q (l : List I) : addTerms D.q l =
    Aff.mk 0 (l.map fun i => (1,.mass (slot 1 (D.order.idxOf i)))) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [addTerms,ih]
    simp only [Model.q,Aff.mass,Aff.add,zero_add,List.map_cons,List.singleton_append]

theorem objective_eq :
    objective (WordList.encode (D.order.dedup.map d)) = row (tag D k d) D.price := by
  rw [objective,Model.price,sum_q,row,terms,List.map_map]
  apply congrArg (fun w => pairBits (w,BinaryRational.encode 0))
  refine walk_eq D.order.dedup d _ (fun i h => ?_)
  rw [Function.comp_apply,discardPrefix_pairBits]
  exact cell_eq D k d i (List.mem_dedup.mp h)

noncomputable def price (w : Word) := objective (KeepLast.run (identifiers w))

noncomputable def price_machine : PolyComputes price :=
  let proof := after (after identifiers_machine KeepLast.machine) objective_machine
  proof

theorem price_eq (hd : Function.Injective d) :
    price (WordList.encode (D.order.map (record D k d))) = row (tag D k d) D.price := by
  rw [price,identifiers_eq,KeepLast.eq,List.dedup_map_of_injective hd,objective_eq]

end Polylog.Exact.Compile
