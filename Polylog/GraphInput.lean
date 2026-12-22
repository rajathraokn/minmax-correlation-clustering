import Polylog.GraphTotals

/-! The signed weighted matrix is listed in vertex order. A row
contains the source identifier, one target and its two weights per
entry, and the identifiers of hard neighbors in the same order. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

variable {V : Type} (c : V → Word) (G : Graph V)

def weight (u v : V) :=
  pairBits (c v,pairBits (BinaryRational.encode (G.pos u v),BinaryRational.encode (G.neg u v)))

variable [LinearOrder V]

def links (u : V) := listKey (weight c G u) G.verts.sort

variable [DecidableRel G.hard]

def site (u : V) :=
  pairBits (c u,pairBits (links c G u,setKey c (G.verts.filter (G.hard u))))

def graph := listKey (site c G) G.verts.sort

def vertices (w : Word) := walk SparseBits.name [] w

noncomputable def vertices_machine : PolyComputes vertices :=
  walk_machine SparseBits.name_machine (const_computes []) id_computes

theorem vertices_eq : vertices (graph c G) = setKey c G.verts := by
  refine walk_eq G.verts.sort (site c G) c (fun u _ => ?_)
  rw [SparseBits.name,discardPrefix_pairBits,site,extractPrefix_pairBits]

end Polylog.Exact.Compile
