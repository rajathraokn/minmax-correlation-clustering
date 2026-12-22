import Polylog.JointBundle

/-! Assemble the entire grid solver input from the graph, two domains, the saved metric, scalar parameters and the named lists of clauses. -/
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

noncomputable def make (b : ℕ) (x : Word) :=
  let env := items x
  let saved := context x
  let w := accum x
  let ids := identifiers w
  let blocks := collect piece (pack env (context saved) ids) w
  pack (headerRows env saved ++ blocks) (requests (accum env) ids)
    (ScaleInput.mesh b (items env))

noncomputable def make_machine (b : ℕ) (hb : 0 < b) : PolyComputes (make b) :=
  let env := items_computes
  let saved := context_computes
  let w := accum_computes
  let ids := after w identifiers_machine
  let blocks := collect_machine piece_machine (pack_computes env (after saved context_computes) ids) w
  let vars := requests_machine (after env accum_computes) ids
  let mesh := after (after env items_computes) (ScaleInput.mesh_machine b hb)
  pack_computes ((headerRows_machine env saved).append blocks) vars mesh

variable {V J : Type} [LinearOrder V] [Fintype V] [DecidableEq J]
    (c : V → Word) (d : J → Word) (A : Form V J) [DecidableRel A.G.hard]
    (Y : Finset V) (order : List ↥A.I) (T : ↥A.I → Net V)

def source := pack (environment c A Y) (frozen c A) (listKey (packet c d A Y T) order)

theorem make_eq (hc : Function.Injective c) (hd : Function.Injective d)
    (full : A.G.verts = Finset.univ) (b : ℕ) (hb : 0 < b) :
    make b (source c d A Y order T) =
      raw (varKey c) (duo c (duo d c)) (manyModel A Y order T)
        (chooseScale A.G.verts.card b).meshSize := by
  have old : context (frozen c A) = BinaryRational.encode A.E := by rw [frozen,context_pack]
  have dom : accum (environment c A Y) = setKey c Y := by rw [environment,accum_pack]
  have g : items (environment c A Y) = graph c A.G := by rw [environment,items_pack]
  simp only [make,source,items_pack,context_pack,accum_pack,names_eq,old,dom,g,
    headerRows_eq c A Y hc full,bundle_eq c d A Y order T hc hd full,append_rows,
    requests_eq c d hd A Y order T,ScaleInput.mesh_eq c A.G b hb]
  rfl

end Polylog.Exact.JointBits
