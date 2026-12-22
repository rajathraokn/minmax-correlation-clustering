import Polylog.GraphAggregate

/-! The common denominator is computed from all signed pairs, including
the diagonal. It stays binary throughout the algorithm. -/
namespace Polylog.Exact.ScaleInput
open Shared.LP Work
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Compile
open SparseBits (after)
open BinaryArithmetic
attribute [local irreducible] WordList.mapWith
open BinaryRational (denominator denominator_computes denominator_encode)

def factors (x : Word) :=
  let w := discardPrefix (discardPrefix x)
  prod (denominator (extractPrefix w)) (denominator (discardPrefix w))

noncomputable def factors_machine : PolyComputes factors :=
  let w := second discardPrefix_computes
  NatOps.mul (after (first w) denominator_computes) (after (second w) denominator_computes)

noncomputable def rowDen (x : Word) :=
  let w := extractPrefix (discardPrefix (discardPrefix x))
  NaturalArray.productWords (walk factors [] w)

noncomputable def rowDen_machine : PolyComputes rowDen :=
  let w := first (second discardPrefix_computes)
  let proof := after (walk_machine factors_machine (const_computes []) w) NaturalArray.productWords_computes
  proof

noncomputable def den (w : Word) := NaturalArray.productWords (walk rowDen [] w)

noncomputable def den_machine : PolyComputes den :=
  let proof := after (walk_machine rowDen_machine (const_computes []) id_computes) NaturalArray.productWords_computes
  proof

variable {V : Type} (c : V → Word) (G : Graph V)

def factor (u v : V) := (G.pos u v).den * (G.neg u v).den

theorem factors_eq (u v : V) :
    factors (pairBits ([],weight c G u v)) = (factor G u v).bits := by
  simp only [factors,weight,discardPrefix_pairBits,extractPrefix_pairBits,denominator_encode,
    prod_eq,factor]

variable [LinearOrder V] [DecidableRel G.hard]

theorem rowDen_eq (u : V) :
    rowDen (pairBits ([],site c G u)) = (∏ v ∈ G.verts, factor G u v).bits := by
  simp only [rowDen,site,extractPrefix_pairBits,discardPrefix_pairBits,links,listKey]
  rw [walk_eq (G.verts.sort (· ≤ ·)) (weight c G u) (fun v => (factor G u v).bits)
    (fun v _ => factors_eq c G u v)]
  exact product_eq G.verts _

theorem den_eq : den (graph c G) = (Units.den G).bits := by
  rw [den,graph,listKey,walk_eq (G.verts.sort (· ≤ ·)) (site c G)
    (fun u => (∏ v ∈ G.verts, factor G u v).bits) (fun u _ => rowDen_eq c G u),
    Units.den,Finset.prod_product]
  exact product_eq G.verts (fun u => ∏ v ∈ G.verts, factor G u v)

end Polylog.Exact.ScaleInput
