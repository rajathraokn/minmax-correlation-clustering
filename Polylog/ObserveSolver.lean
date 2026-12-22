import Polylog.ObserveAnswer

namespace Polylog.Exact.SparseBits
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Polylog.Exact.Dense
attribute [local irreducible] WordList.mapWith
open WordList.Fold

def withRows (p : Instance) (k : Var p.V → Word) (rs : Rows p.V) :=
  pairBits (input p k,rows k rs)

def observed (p : Instance) (rs : Rows p.V) :=
  (p.D.primal p.m).map fun f => rs.map (Aff.eval (decode (p.D.dataRows p.m) f))

theorem observe_uniform :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ (p : Instance) (k : Var p.V → Word), Function.Injective k →
      ∀ rs, run (withRows p k rs) = Model.vectorCode (observed p rs) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := uniform
  let addr := after (after extractPrefix_computes retain_machine) identifiers_machine
  have h := after (pack_computes (after extractPrefix_computes hg) addr discardPrefix_computes)
    answer_machine
  refine ⟨_,⟨h⟩,fun p k inj rs => ?_⟩
  have ids : identifiers (retain (input p k)) = namesWord p k := by
    rw [input,retain_eq,identifiers_eq k inj]
    rfl
  rw [withRows,extractPrefix_pairBits,discardPrefix_pairBits,eq p k inj,ids]
  exact answer_eq p k inj rs (p.D.primal p.m)

end Polylog.Exact.SparseBits
