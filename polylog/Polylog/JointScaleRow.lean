import Polylog.JointEnvelope

/-! Each old query identifier specifies a position in the stored four-index vector. The maximum uses the same fixed scale as the joint links. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open Fund.Packed (axes vector arrayWord Axis)

noncomputable def contributionAt (x : Word) :=
  let env := extractPrefix x
  let row := accum env
  let a := extractPrefix row
  let p := discardPrefix row
  let idx := pairBits (extractPrefix p,pairBits (discardPrefix x,discardPrefix p))
  scale 128 (mul a (readPair (items env) (context env) idx))

noncomputable def contributionAt_machine : PolyComputes contributionAt :=
  let env := extractPrefix_computes
  let r := after env accum_computes
  let p := second r
  let idx := (first p).pair (discardPrefix_computes.pair (second p))
  let t := readPair_machine (after env items_computes) (after env context_computes) idx
  scale_machine 128 (mul_machine (first r) t)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (hc : Function.Injective c) (A : Form V (V × V)) (x : Axis V → ℚ)

noncomputable def scaleContext (u v : V) :=
  pack (axesWord (setKey c Finset.univ)) (arrayWord (Fund.Packed.vector (axes V) x).data)
    (pairBits (BinaryRational.encode A.E,pairBits (c u,c v)))

include hc

theorem contributionAt_eq (u v : V) (i : ↥A.I) :
    contributionAt (pairBits (scaleContext c A x u v,duo c c i.val)) =
      BinaryRational.encode (128*A.E*x (u,i.val,v)) := by
  have t := axis_eq c hc x (u,i.val,v)
  simp only [duo] at t
  simp only [contributionAt,scaleContext,duo,extractPrefix_pairBits,discardPrefix_pairBits,
    items_pack,context_pack,accum_pack,t,mul_eq,scale_eq,mul_assoc]

theorem maximum_eq (u v : V) (order : List ↥A.I) (all : ∀ i, i ∈ order) :
    peak (walk contributionAt (scaleContext c A x u v)
      (listKey (duo c c) (order.map Subtype.val))) =
    BinaryRational.encode (A.shared x u v) := by
  have h := walk_eq (f := contributionAt) (c := scaleContext c A x u v) order
    (fun i => duo c c i.val) (fun i => BinaryRational.encode (128*A.E*x (u,i.val,v)))
    (fun i _ => contributionAt_eq c hc A x u v i)
  have e := peak_eq (order.map fun i => 128*A.E*x (u,i.val,v))
  rw [envelope_eq A order all x u v,RationalArray.encode,List.map_map] at e
  rw [listKey,List.map_map]
  exact (congrArg peak h).trans e

end Polylog.Exact.JointBits
