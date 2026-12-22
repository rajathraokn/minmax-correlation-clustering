import Polylog.SparseCode

namespace Polylog.Exact.SparseBits
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
attribute [local irreducible] WordList.mapWith WordList.Fold.run

variable {V : Type} (k : Var V → Word)

def name (x : Word) := extractPrefix (discardPrefix x)
noncomputable def name_machine : PolyComputes name :=
  discardPrefix_computes.comp extractPrefix_computes

def names (x : Word) := WordList.mapWith name (pairBits ([],name x))
noncomputable def names_machine : PolyComputes names :=
  ((const_computes []).pair name_machine).comp (WordList.mapWith_computes name_machine)

theorem names_eq (r : Aff V) :
    names (pairBits ([],row k r)) = WordList.encode ((r.terms.map Prod.snd).map k) := by
  simp only [names,name,row,terms,term,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.mapWith_encode,List.map_map,Function.comp_def]

noncomputable def gather (x : Word) :=
  ShortFold.run Join.snoc (WordList.mapWith names (pairBits ([],x)))

noncomputable def gather_machine : PolyComputes gather :=
  (((const_computes []).pair id_computes).comp (WordList.mapWith_computes names_machine)).comp
    (ShortFold.machine Join.snoc_machine)

theorem gather_eq (L : Rows V) :
    gather (rows k L) = WordList.encode ((L.flatMap fun r => r.terms.map Prod.snd).map k) := by
  have v := Join.eq (L.map fun r => (r.terms.map Prod.snd).map k)
  simp only [List.map_map,Function.comp_def] at v
  rw [gather,rows,WordList.mapWith_encode]
  simp only [List.map_map,Function.comp_def,names_eq]
  rw [v,List.map_flatMap,List.flatMap_def]
  simp only [List.map_map,Function.comp_def]

noncomputable def identifiers (x : Word) := KeepLast.run (gather x)
noncomputable def identifiers_machine : PolyComputes identifiers :=
  gather_machine.comp KeepLast.machine

theorem identifiers_eq [DecidableEq V] (inj : Function.Injective k) (L : Rows V) :
    identifiers (rows k L) = WordList.encode ((keys L).map k) := by
  rw [identifiers,gather_eq,KeepLast.eq,List.dedup_map_of_injective inj,keys]

end Polylog.Exact.SparseBits
