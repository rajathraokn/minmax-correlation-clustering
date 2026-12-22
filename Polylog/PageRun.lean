import Polylog.EmitRun

/-! Compacting a solved table changes its time indices. Its pair order, slot count and padding factor stay fixed. Thus level tickets use the original templates. -/

namespace Polylog.Exact.PageBits
open Compile Shared.LP Work Fund Fund.Sheet Anchor
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open ScaleInput (node)
open WordList.Fold
open Fund.Packed (axes bufferWord capture)
open LevelBits (initial initial_eq initial_machine vectorWord)
open SupplyBits (config view)
attribute [local irreducible] Model.run jointAnswer Samples.offset
attribute [local instance] OldBits.planHard

section
variable {V : Type} [LinearOrder V] [Fintype V] {D : Sheet V} {A : Scale}
    {r : Request V} {P : Plan V} (h : D.Ready A r P)
    {j : ℕ} (a : D.active A r j) {M : Page V}
    (paths : Paths h) (done : (source h).prepare = .ok M)
include done

include paths in
theorem prepared_level :
    EmitBits.fromTemplates j.bits r.m.bits
      (EventBits.templates (base h j) (h.scene j a)) (accum (SlotBits.bundle A)) =
          listKey EmitBits.code (M.ticketsAt j) := by
  obtain ⟨f,rfl,tables⟩ := Sheet.prepared h done
  let page := (D.schedule A r).page r f
  have correct : page.Matches P r := (h.sound paths).page done
  have nd : (page.T.F j).order.Nodup := Finset.sort_nodup ..
  have e := EmitBits.level_eq correct (show page.T.active j from a) nd
  have tab : page.A j = Sheet.full h a := (tables j a).2
  rw [tab] at e
  rw [EmitBits.fromTemplates,EmitBits.extract_names,SlotBits.bundle,accum_pack]
  exact e

theorem prepared_list :
    M.tickets = ((D.schedule A r).levels r).flatMap M.ticketsAt := by
  obtain ⟨_,rfl,_⟩ := Sheet.prepared h done
  rfl
end

/-! The level word and the remaining request depth determine the ticket list of a successful page. The level number is already included in the word. -/

section
noncomputable def emit (b : ℕ) (arg depth : Word) :=
  let env := items arg
  let j := discardPrefix (accum env)
  let ts := discardPrefix (accum (QueryBits.prepareLevel arg))
  let rs := accum (SlotBits.fromGraph b (items env))
  EmitBits.fromTemplates j depth ts rs

noncomputable def emit_machine (b : ℕ) (hb : 0 < b) {f g : Word → Word}
    (arg : PolyComputes f) (depth : PolyComputes g) :
    PolyComputes (fun w => emit b (f w) (g w)) :=
  let env := after arg items_computes
  let j := second (after env accum_computes)
  let ts := second (after (after arg QueryBits.prepareLevel_machine) accum_computes)
  let rs := after (after (after env items_computes) (SlotBits.fromGraph_machine b hb)) accum_computes
  EmitBits.fromTemplates_machine j depth ts rs

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {r : Request V} {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

theorem emit_eq {L : EventLog V} {x : RootPoint V} {a : Address V} {M : Page V}
    (full : G.verts = Finset.univ) (valid : Compute.Good G b k L) (path : Track G b k L x a r u)
    (done : (source u.ready).prepare = .ok M) (j : ℕ)
    (live : u.data.active (chooseScale G.verts.card b) r j) :
    emit b (QueryBits.input L u j) r.m.bits = listKey EmitBits.code (M.ticketsAt j) := by
  rw [emit,QueryBits.prepareLevel_eq (u := u) full L j live]
  simp only [SupplyBits.input,QueryBits.input,items_pack,accum_pack,discardPrefix_pairBits,
    SlotBits.fromGraph_eq]
  exact prepared_level u.ready live (LevelBits.reached_paths valid path) done
end

end Polylog.Exact.PageBits
