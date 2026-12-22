import Polylog.DebitRun
import Polylog.ScaleModel
import Polylog.PreparedLP

/-! The fixed part of the task consists of dimensions and the peak,
the three static fields of the query template, and the recovery table.
The machine supplies all price choices and the scan length. -/
namespace Polylog.Exact.Votes.Seed
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold
open UnitBox (Word)

def encode (dim : Word) (p : Layout) (t : Columns) :=
  pack dim (pack p.header (cells p.rows) p.price) t.encode

def cap (x : Word) := context (Scales.run (items x))
def markers (x : Word) := cap x ++ items (items x) ++ context (items x)
noncomputable def costTail (x : Word) :=
  pack (BinaryRational.natWords (cap x)) (accum (context x)) (Debit.build (cap x))
noncomputable def layout (x : Word) :=
  pack (items (context x)) (context (context x)) (costTail x)
def steps := BinaryEllipsoidInitial.dummy ∘ markers
noncomputable def whole (x : Word) := pairBits (pack (steps x) (layout x) [],accum x)
noncomputable def run : Word → Word := Task.optimize ∘ whole

attribute [local irreducible] Scales.run Debit.build Task.optimize

noncomputable def cap_machine : PolyComputes cap :=
  (items_computes.comp Scales.machine).comp context_computes
noncomputable def markers_machine : PolyComputes markers :=
  (cap_machine.append (items_computes.comp items_computes)).append
    (items_computes.comp context_computes)
noncomputable def cost_machine : PolyComputes costTail :=
  pack_computes (cap_machine.comp BinaryRational.natWords_computes)
    (context_computes.comp accum_computes) (cap_machine.comp Debit.machine)
noncomputable def layout_machine : PolyComputes layout :=
  pack_computes (context_computes.comp items_computes)
    (context_computes.comp context_computes) cost_machine
noncomputable def steps_machine : PolyComputes steps :=
  markers_machine.comp BinaryEllipsoidInitial.dummy_computes
noncomputable def whole_machine : PolyComputes whole :=
  (pack_computes steps_machine layout_machine (const_computes [])).pair accum_computes
noncomputable def machine : PolyComputes run := whole_machine.comp Task.machine

theorem layout_eq (dim : Word) (p : Layout) (t : Columns)
    (height : context (Scales.run dim) = p.cap.bits)
    (amts : p.amounts = Faces.amounts (Faces.prices p.cap) 0) :
    layout (encode dim p t) = p.encode := by
  simp only [layout,encode,items_pack,context_pack,costTail,cap,accum_pack,height,
    BinaryRational.natWords_bits,Debit.build_eq,Layout.encode,amts,Debit.debits,
    Fund.Packed.rational_eq]

theorem steps_eq (dim : Word) (p : Layout) (t : Columns)
    (height : context (Scales.run dim) = p.cap.bits) :
    steps (encode dim p t) =
      WordList.encode (blanks (p.cap.bits.length + (items dim).length + (context dim).length)) := by
  simp only [steps,Function.comp_apply,BinaryEllipsoidInitial.dummy,WordList.repeatWords_pair,
    markers,cap,encode,items_pack,height,List.length_append,blanks]

end Polylog.Exact.Votes.Seed
