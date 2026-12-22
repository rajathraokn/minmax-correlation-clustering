import Polylog.TrackTrim

/-! Compose the solver, clock scan and two suffix scans. The solver is run once before either scan. The polynomial machine is chosen before all graph and history data. -/
namespace Polylog.Exact.TrackBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open Fund.Packed.Numeric (clockWords clock_machine clock_value)
open WordList.Fold

noncomputable def annotate (x : Word) :=
  let s := cutoff (makeParams (items x)) (context x) (accum x)
  pack s (context x) (accum x)

noncomputable def annotate_machine : PolyComputes annotate :=
  let s := cutoff_machine (after items_computes makeParams_machine) context_computes accum_computes
  pack_computes s context_computes accum_computes

def solve (g : Word → Word) (x : Word) :=
  pack (extractPrefix x) (discardPrefix x) (g (discardPrefix x))

noncomputable def solve_machine {g : Word → Word} (h : PolyComputes g) :
    PolyComputes (solve g) :=
  pack_computes extractPrefix_computes discardPrefix_computes (after discardPrefix_computes h)

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

def input (L : ℕ) :=
  pairBits (rawParams t.K t.width L,sequenceInput S t p)

theorem annotate_eq (L : ℕ) (full : G.verts = Finset.univ) :
    annotate (pack (rawParams t.K t.width L) (sequenceInput S t p) (batchWord (S.batch t p))) =
      pack (S.offset t p L).bits (sequenceInput S t p) (batchWord (S.batch t p)) := by
  simp only [annotate,items_pack,context_pack,accum_pack,makeParams_eq]
  have e := cutoff_eq S t p L full
  unfold params at e
  rw [e]

attribute [local irreducible] jointAnswer Samples.offset Samples.trim Samples.batch

theorem uniform_trim (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V} [DecidableRel G.hard]
      {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B) (L : ℕ), G.verts = Finset.univ →
      S.grid = (chooseScale G.verts.card b).meshSize →
      Family (t.form p) S.Y (S.nets t F) S.N →
      run (input S t p L) =
        pack (S.offset t p L).bits (sequenceInput (S.trim t p L) t p)
          (batchWord ((S.trim t p L).batch t p)) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := JointBits.uniform_batch b hb
  let M := (solve_machine hg).comp (annotate_machine.comp trimSaved_machine)
  refine ⟨_,⟨M⟩,?_⟩
  intro V ord ft F G rel B S t p L full grid path
  rw [Function.comp_apply,Function.comp_apply,solve,input,extractPrefix_pairBits,
    discardPrefix_pairBits,eq S t p full grid path,annotate_eq S t p L full,trimSaved_eq]

end Polylog.Exact.TrackBits
