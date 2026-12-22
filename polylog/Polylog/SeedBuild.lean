import Polylog.SlotBuild
import Polylog.ColumnBuild

namespace Polylog.Exact.Dense.Instance
open Shared.LP Faces Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
variable (p : Instance)

theorem rowCount_eq : (p.D.queryRows p.m).length = p.nr+p.nf+p.nf+1 := by
  rw [Model.queryRows_length,nf,Model.flags_length,nr,Model.askRows]
  omega

theorem start_build : Builds integralData (fun p =>
    UnitBox.start (p.D.queryRows p.m).length p.nc) := by
  have n := readPrice.positions.count
  have r := readRows.count
  have f := flags.count
  have rows := ((r.append f).append f).append (Builds.const integralData [true])
  refine (n.pair (rows.pair (Builds.const _ (pairBits (Nat.bits 1,[]))))).change (fun p => ?_)
  rw [rowCount_eq,UnitBox.start,List.replicate_add,List.replicate_add,List.replicate_add]
  rfl

theorem header_eq : (p.D.plan p.m).header =
    UnitBox.start (p.D.queryRows p.m).length p.nc ++ series p.d p.mainRow := by
  rw [← base_eq]
  rfl

theorem header_build : Builds integralData (fun p => (p.D.plan p.m).header) :=
  (start_build.append main_build).change (fun p => p.header_eq.symm)

theorem seed_build : Builds integralData (fun p => p.D.seed p.m) :=
  readDimensions.pack (header_build.pack cells_build price_build) table_build

def coordinates := Model.coordinates (p.D,p.m)

theorem optimizer : Builds data (fun p => Model.vectorCode p.coordinates) :=
  (clear_eq.trans seed_build).next Seed.machine (fun p => p.D.seed_result p.m)

/-- One polynomial and one binary machine, fixed before the vertex and
key types. The input is the dense rational program in its original
column order. The full graph-to-program reduction is separate. -/
theorem uniform :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ p : Instance, run p.data = Model.vectorCode p.coordinates :=
  optimizer

end Polylog.Exact.Dense.Instance
