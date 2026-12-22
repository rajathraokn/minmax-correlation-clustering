import Polylog.MovementRun

/-! Instantiate the same movement pass on the two-coordinate tape and the four-coordinate joint path. -/
namespace Polylog.Exact.MarkBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Motion
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open TrackBits (restrictVector restrictVector_eq restrictVector_machine number_range)
open WordList.Fold

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)

noncomputable def oldReader (hc : Function.Injective c) (f : ℕ → V × V → ℚ) : Reader V V f where
  vertex := c
  column := c
  keys := cross (setKey c Finset.univ) (setKey c Finset.univ)
  entries i := JointBits.metric (fun x y => f i (x,y))
  correct i v a := JointBits.metric_eq c hc (fun x y => f i (x,y)) v a

noncomputable def jointReader (hc : Function.Injective c) (f : ℕ → Axis V → ℚ) :
    Reader V ((V × V) × V) f where
  vertex := c
  column := duo (duo c c) c
  keys := JointBits.axesWord (setKey c Finset.univ)
  entries i := arrayWord (Fund.Packed.vector (axes V) (f i)).data
  correct i v a := JointBits.axis_eq c hc (f i) (v,a)

variable (hc : Function.Injective c)
include hc

theorem old_path (t : Fund.Tape V) (Y : Finset V) (b : ℕ) (z : ℚ) :
    let r := oldReader c hc t.f
    let E := changes Y Y t.f b z t.N
    run (r.input Y Y.sort b z t.N) =
      pairBits (setKey (fun v => timeWord (crossing Y t.f b z t.N v)) Y,
        listKey (r.entries ∘ Motion.tick E t.N) (List.range (E.card+2))) := by
  have e := run_eq (oldReader c hc t.f) Y Y.sort b z t.N (Finset.sort_nodup ..)
  simpa only [Finset.sort_toFinset] using e

end Polylog.Exact.MarkBits
