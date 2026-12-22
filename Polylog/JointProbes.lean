import Polylog.JointPoint

/-! Compile observations independently of the order used in the objective. This leaves the constraints, price and optimizer unchanged. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

noncomputable def archived (x ids l : Word) :=
  let keys := identifiers (context x)
  let a := renameRows baseVar (walk pointCell ids l)
  let b := walk slackCell keys l
  pairBits (pairBits (constraints x,price (context x)),pairBits (a,b))

noncomputable def archived_machine {f g h : Word → Word}
    (x : PolyComputes f) (ids : PolyComputes g) (l : PolyComputes h) :
    PolyComputes (fun w => archived (f w) (g w) (h w)) :=
  let order := after x context_computes
  let core := (after x constraints_machine).pair (after order price_machine)
  let a := after (walk_machine pointCell_machine ids l) (renameRows_machine baseVar_machine)
  let b := walk_machine slackCell_machine (after order identifiers_machine) l
  core.pair (a.pair b)

variable {V J : Type} [LinearOrder V] [Fintype V] [DecidableEq J]
    (c : V → Word) (d : J → Word) (A : Form V J)
    (Y : Finset V) (order : List ↥A.I) (T : ↥A.I → Net V)
    (hc : Function.Injective c) (hd : Function.Injective d) (all : ∀ i, i ∈ order)
include hc hd all

theorem archived_eq (m : ℕ) (l : List (V × J × V)) :
    let D := manyModel A Y order T
    let a := duo c (duo d c)
    let k := tag D (varKey c) a
    archived (raw (varKey c) a D m) (listKey d (order.map Subtype.val)) (listKey a l) =
      pairBits (SparseBits.input (Model.packedProblem (D,m)) k,probes D k l) := by
  intro D a k
  have act (v : Var V) : k (v.move (slot 0)) = baseVar (varKey c v) := lifted D (varKey c) a v
  have ctx : context (raw (varKey c) a D m) =
      WordList.encode (D.order.map (record D (varKey c) a)) := context_pack ..
  have inj : Function.Injective a := duo_injection hc (duo_injection hd hc)
  simp only [archived,constraints_eq,ctx,identifiers_eq,price_eq D _ _ inj]
  have point : walk pointCell (listKey d (order.map Subtype.val)) (listKey a l) =
      rows (varKey c) (l.map D.coord) := pointList_eq c d A Y order T hd all l
  rw [point,renameRows_eq act]
  have s := slackList_eq D c a inj l
  change walk slackCell (WordList.encode (D.order.map a)) (listKey a l) = _ at s
  simp only [s,probes,move,List.map_map]
  rfl

end Polylog.Exact.JointBits
