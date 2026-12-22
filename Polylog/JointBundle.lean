import Polylog.JointPart

/-! Each occurrence keeps its original identifier. Repeated identifiers are assigned to the first occurrence, as in the semantic model. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

noncomputable def piece (x : Word) :=
  let p := extractPrefix x
  let r := discardPrefix x
  component (items p) (context p) (index (items r) (accum p)) (context r) (accum r)

noncomputable def piece_machine : PolyComputes piece :=
  let p := extractPrefix_computes
  let r := discardPrefix_computes
  let k := index_machine (after r items_computes) (after p accum_computes)
  component_machine (after p items_computes) (after p context_computes)
    k (after r context_computes) (after r accum_computes)

variable {V J : Type} [LinearOrder V] [Fintype V] [DecidableEq J]
    (c : V → Word) (d : J → Word) (A : Form V J) [DecidableRel A.G.hard]
    (Y : Finset V) (order : List ↥A.I) (T : ↥A.I → Net V)

def packet (i : ↥A.I) :=
  pack (d i.val) (question c (A.Q i)) (listKey (clause c) ((T i).emit Y 0 1))

omit [Fintype V] [DecidableEq J] [DecidableRel A.G.hard] in
theorem names_eq :
    identifiers (listKey (packet c d A Y T) order) = listKey d (order.map Subtype.val) := by
  rw [listKey,listKey,List.map_map]
  refine walk_eq order (packet c d A Y T) (d ∘ Subtype.val) (fun i _ => ?_)
  rw [SparseBits.name,discardPrefix_pairBits,packet,pack,extractPrefix_pairBits]
  rfl

variable (hc : Function.Injective c) (hd : Function.Injective d)
    (full : A.G.verts = Finset.univ)
include hc hd full

theorem piece_eq (i : ↥A.I) (h : i ∈ order) :
    piece (pairBits (pack (environment c A Y) (BinaryRational.encode A.E)
      (listKey d (order.map Subtype.val)),packet c d A Y T i)) =
    rows (varKey c) (part A i (order.idxOf i) ((T i).emit Y 0 1)) := by
  have inj : Function.Injective (fun i : ↥A.I => d i.val) := hd.comp Subtype.val_injective
  have j := index_eq _ inj h
  have ids : listKey d (order.map Subtype.val) = listKey (fun i => d i.val) order := by
    rw [listKey,listKey,List.map_map]
    rfl
  simp only [piece,packet,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,ids,j,component_eq c A Y hc full]

theorem bundle_eq :
    collect piece (pack (environment c A Y) (BinaryRational.encode A.E)
      (listKey d (order.map Subtype.val))) (listKey (packet c d A Y T) order) =
    rows (varKey c) (bundle order fun i => part A i (order.idxOf i) ((T i).emit Y 0 1)) :=
  collect_eq order (packet c d A Y T) (row (varKey c))
    (fun i => part A i (order.idxOf i) ((T i).emit Y 0 1))
    (piece_eq c d A Y order T hc hd full)

end Polylog.Exact.JointBits
