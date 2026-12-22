import Polylog.FlatClock

/-! On failure the solver input already contains every retained system. Reusing the same records produces the specified repair even when the supplier serves a larger domain. -/
namespace Polylog.Exact.FlatNet
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Net Query Clause)
open ScaleInput (add add_eq)
open BinaryArithmetic
open WordList.Fold

open ScaleInput (node)
open JointBits (source)

noncomputable def commit (x p : Word) :=
  install (accum x) (vertices (items (items x))) p

noncomputable def commit_machine {f g : Word → Word} (x : PolyComputes f) (p : PolyComputes g) :
    PolyComputes (fun w => commit (f w) (g w)) :=
  let vs := after (after (after x items_computes) items_computes) vertices_machine
  install_machine (after x accum_computes) vs p

variable {V J : Type} [LinearOrder V] [Fintype V]
    (d : J → Word) (A : Shared.Form V J) [DecidableRel A.G.hard] (Z : Finset V)
    (order : List ↥A.I) (T : ↥A.I → Net V)

theorem commit_eq (full : A.G.verts = Finset.univ) (W : Finset V) (P : Net V) :
    commit (source node d A Z order T) (chunk node W P) =
      chunk node W (Net.splice A.Q Z T P order) := by
  rw [commit,source,items_pack,accum_pack,JointBits.environment,items_pack,vertices_eq,full]
  exact install_eq (fun i : ↥A.I => d i.val) A.Q Z T W P order

open Anchor
variable {F : Scene V} {G : Graph V} [DecidableRel G.hard] {B : ℚ}

abbrev formHard (t : Table V) (h : F.Valid G B) : DecidableRel (t.form h).G.hard :=
  inferInstanceAs (DecidableRel G.hard)

attribute [local instance] formHard

theorem repair_eq (t : Table V) (h : F.Valid G B) (full : G.verts = Finset.univ)
    (Y W : Finset V) (U : t.PairId F → Net V) (P : Net V) :
    commit (source node (duo node node) (t.form h) Y (t.pairOrder F) U) (chunk node W P) =
      chunk node W (t.repair h Y U P) :=
  commit_eq _ (t.form h) Y (t.pairOrder F) U full W P

end Polylog.Exact.FlatNet
