import Polylog.LevelOutput

/-! A polynomial-time level computation, given its domain and forest history. The supplied scale fixes the machine before the graph and all history data. This does not yet construct the history. -/
namespace Polylog.Exact.LevelBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open JointBits (metric project project_machine project_eq)
open MarkBits (timeWord crossing columns)
open WordList.Fold

noncomputable def finish (x : Word) :=
  let cut := discardPrefix x
  let cfg := TrackBits.makeParams (extractPrefix x)
  let args := pack cfg (context cut) (accum cut)
  pairBits (cut,publish (arrange args))

noncomputable def finish_machine : PolyComputes finish :=
  let cut := discardPrefix_computes
  let cfg := after extractPrefix_computes TrackBits.makeParams_machine
  let args := pack_computes cfg (after cut context_computes) (after cut accum_computes)
  cut.pair (after (after args arrange_machine) publish_machine)

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

def saved (L : ℕ) :=
  let u := S.trim t p L
  let cut := pack (S.offset t p L).bits (sequenceInput u t p) (batchWord (u.batch t p))
  pairBits (cut,pack (optional (u.build t p)) (hitWord u t p) (pathWord (u.freeze t p)))

theorem finish_eq (L : ℕ) (full : G.verts = Finset.univ) :
    let u := S.trim t p L
    finish (pairBits (TrackBits.rawParams t.K t.width L,
      pack (S.offset t p L).bits (sequenceInput u t p) (batchWord (u.batch t p)))) =
        saved S t p L := by
  have cfg : TrackBits.makeParams (TrackBits.rawParams t.K t.width L) = TrackBits.params t L :=
    TrackBits.makeParams_eq _ _ _
  dsimp only
  simp only [finish,extractPrefix_pairBits,discardPrefix_pairBits,context_pack,accum_pack,
    cfg,arrange_eq _ t p L full,publish_eq,saved]

theorem uniform_level (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V} [DecidableRel G.hard]
      {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B) (L : ℕ), G.verts = Finset.univ →
      S.grid = (chooseScale G.verts.card b).meshSize →
      Family (t.form p) S.Y (S.nets t F) S.N →
      run (TrackBits.input S t p L) = saved S t p L := by
  obtain ⟨g,⟨hg⟩,eq⟩ := TrackBits.uniform_trim b hb
  let pair (x : Word) := pairBits (extractPrefix x,g x)
  refine ⟨finish ∘ pair,⟨(extractPrefix_computes.pair hg).comp finish_machine⟩,?_⟩
  intro V ord ft F G rel B S t p L full grid path
  have head : extractPrefix (TrackBits.input S t p L) = TrackBits.rawParams t.K t.width L := by
    rw [TrackBits.input,extractPrefix_pairBits]
  rw [Function.comp_apply]
  unfold pair
  rw [head,eq S t p L full grid path]
  exact finish_eq S t p L full

end Polylog.Exact.LevelBits
