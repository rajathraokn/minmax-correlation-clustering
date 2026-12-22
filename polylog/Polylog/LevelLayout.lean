import Polylog.LevelInfo

/-! The movement scan takes the original capacity and width, the active anchor columns and the decoded vector data. No crossing list is supplied as input. -/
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

noncomputable def layout (roster y cfg data : Word) :=
  let keys := axesWord (items roster)
  let cols := cross (context roster) y
  pack y (pairBits (items cfg,context cfg)) (pack keys cols data)

noncomputable def layout_machine {a b d e : Word → Word}
    (roster : PolyComputes a) (y : PolyComputes b) (cfg : PolyComputes d)
    (data : PolyComputes e) : PolyComputes (fun x => layout (a x) (b x) (d x) (e x)) :=
  let keys := after (after roster items_computes) axesWord_machine
  let cols := cross_machine (after roster context_computes) y
  let params := (after cfg items_computes).pair (after cfg context_computes)
  pack_computes y params (pack_computes keys cols data)

noncomputable def arrange (x : Word) :=
  let seq := context x
  let ans := accum x
  let r := roster seq
  let data := points (items r) ans
  pack r (layout r (baseline seq) (items x) data) (finalWord ans)

noncomputable def arrange_machine : PolyComputes arrange :=
  let r := after context_computes roster_machine
  let data := points_machine (after r items_computes) accum_computes
  let view := layout_machine r (after context_computes baseline_machine) items_computes data
  pack_computes r view (after accum_computes finalWord_machine)

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

noncomputable def movementInput :=
  let u := S.freeze t p
  let r := MarkBits.jointReader node node_injective u.path
  r.input F.Y₀ (columns u F) (Quota.threshold u.K) u.width u.N

omit [DecidableRel G.hard] in
theorem layout_eq (L : ℕ) :
    layout (info t p) (setKey node F.Y₀) (TrackBits.params t L) (pathWord (S.freeze t p)) =
      movementInput S t p := by
  simp only [layout,info,items_pack,context_pack,TrackBits.params,TrackBits.settings,
    items_pack,context_pack,setKey,cross_eq]
  rfl

theorem arrange_eq (L : ℕ) (full : G.verts = Finset.univ) :
    arrange (pack (TrackBits.params t L) (sequenceInput S t p) (batchWord (S.batch t p))) =
      pack (info t p) (movementInput S t p) (finalWord (batchWord (S.batch t p))) := by
  have all : items (info t p) = setKey node (Finset.univ : Finset V) := by
    rw [info,items_pack]
  simp only [arrange,items_pack,context_pack,accum_pack,roster_eq S t p full,all,
    points_eq,baseline_eq,layout_eq]

end Polylog.Exact.LevelBits
