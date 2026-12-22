import Polylog.SupplyHeader

/-! Assemble the logged solver input directly from graph, request parameters, address, supplier tape, journal and fixed templates. -/
namespace Polylog.Exact.SupplyBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open Fund.Packed (mask capture point entryWord arrayWord bufferWord)
open TrackBits (frame settings rawParams makeParams makeParams_machine)
open LevelBits (initial initial_eq initial_machine finalWord finalWord_eq finalWord_machine)
open EpochBits (delta delta_eq delta_machine mark mark_eq mark_machine ratio ratio_eq ratio_machine)
open JointBits (metric scale scale_eq scale_machine)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

noncomputable def prepare (x : Word) :=
  let env := items x
  let src := context x
  let raw := items src
  let prior := scan (vertices (items env)) raw (accum src)
  let g := pairBits (extractPrefix (accum env),pairBits (discardPrefix (accum env),items prior))
  let common := pack (items env) (context env) (basis raw prior)
  pack (tune raw (context src)) common
    (pack g (discardPrefix (accum x)) (pairBits (extractPrefix (accum x),context prior)))

noncomputable def prepare_machine : PolyComputes prepare :=
  let env := items_computes
  let src := context_computes
  let raw := after src items_computes
  let graphWord := after env items_computes
  let prior := scan_machine (after graphWord vertices_machine) raw (after src accum_computes)
  let coord := after env accum_computes
  let g := (first coord).pair ((second coord).pair (after prior items_computes))
  let common := pack_computes graphWord (after env context_computes) (basis_machine raw prior)
  pack_computes (tune_machine raw (after src context_computes)) common
    (pack_computes g (second accum_computes)
      ((first accum_computes).pair (after prior context_computes)))

open Fund.Sheet
attribute [local instance] FlatNet.formHard
variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {uPoint : RootPoint V}
    {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

def input (L : EventLog V) (j : ℕ) (live : u.data.active (chooseScale G.verts.card b) r j) :=
  let A := chooseScale G.verts.card b
  let t := base u.ready j
  let p : ((u.data.schedule A r).scene r j).Valid G (k / Units.den G) := u.ready.scene j live
  let env := pack (graph node G) (BinaryRational.encode (k / Units.den G))
    (pairBits (EventBits.route u.data.route,j.bits))
  let src := pack (config u.data A r j) A.P.bits (bufferWord (capture u.data.tape))
  pack env src (pairBits (EventBits.journal node L,EventBits.templates t p))

theorem prepare_eq (full : G.verts = Finset.univ)
    (L : EventLog V) (j : ℕ) (live : u.data.active (chooseScale G.verts.card b) r j) :
    prepare (input (u := u) L j live) = EventBits.reachedInput (u := u) L j live := by
  let A := chooseScale G.verts.card b
  let p : ((u.data.schedule A r).scene r j).Valid G (k / Units.den G) := u.ready.scene j live
  have cfg : tune (config u.data A r j) A.P.bits =
      rawParams (base u.ready j).K (base u.ready j).width A.L := by
    rw [config,tune_eq]
    rfl
  have verts := (vertices_eq node G).trans (congrArg (setKey node) full)
  simp only [prepare,input,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,verts,scan_eq]
  rw [basis_eq u.data A r j (base u.ready j) p,cfg,view,items_pack,context_pack]
  rfl

end Polylog.Exact.SupplyBits
