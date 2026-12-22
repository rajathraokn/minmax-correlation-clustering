import Polylog.JointProbes

/-! In the clustering algorithm a query key is a vertex pair. There are four vertex indices per stored coordinate. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open Work
open Fund.Packed (Axis axes store answerWord)

noncomputable def axesWord (all : Word) := cross all (cross (cross all all) all)

noncomputable def axesWord_machine : PolyComputes axesWord :=
  let v := id_computes
  cross_machine v (cross_machine (cross_machine v v) v)

noncomputable def plan (b : ℕ) (x : Word) :=
  let all := vertices (items (items x))
  archived (make b x) (identifiers (accum x)) (axesWord all)

noncomputable def plan_machine (b : ℕ) (hb : 0 < b) : PolyComputes (plan b) :=
  let all := after (after items_computes items_computes) vertices_machine
  archived_machine (make_machine b hb) (after accum_computes identifiers_machine)
    (after all axesWord_machine)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)
    (A : Form V (V × V)) [DecidableRel A.G.hard] (Y : Finset V)
    (order : List ↥A.I) (T : ↥A.I → Net V)

theorem axesWord_eq :
    axesWord (setKey c Finset.univ) =
      listKey (duo c (duo (duo c c) c)) (axes V) := by
  rw [axesWord,setKey,cross_eq,cross_eq,cross_eq]
  rfl

theorem plan_eq (hc : Function.Injective c) (full : A.G.verts = Finset.univ)
    (all : ∀ i, i ∈ order) (b : ℕ) (hb : 0 < b) :
    let D := manyModel A Y order T
    let m := (chooseScale A.G.verts.card b).meshSize
    let k := tag D (varKey c) (duo c (duo (duo c c) c))
    plan b (source c (duo c c) A Y order T) =
      pairBits (SparseBits.input (Model.packedProblem (D,m)) k,probes D k (axes V)) := by
  have hd := duo_injection hc hc
  rw [plan,make_eq c (duo c c) A Y order T hc hd full b hb]
  have g : vertices (items (environment c A Y)) = setKey c Finset.univ := by
    rw [environment,items_pack,vertices_eq,full]
  simp only [source,items_pack,accum_pack,names_eq,g,axesWord_eq]
  exact archived_eq c (duo c c) A Y order T hc hd all _ _

end Polylog.Exact.JointBits
