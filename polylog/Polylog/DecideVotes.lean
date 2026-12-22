import Polylog.BuildQuery
import Polylog.VoteFold
import Polylog.MachineBox

namespace Polylog.Exact.Votes.Layout
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine Turing
open UnitBox (Word)

noncomputable def askBits (x : Word) :=
  (UnitBox.solveBits (prepare x)).head?.getD false

noncomputable def ask_machine : PolyComputes (fun x => [askBits x]) :=
  (prepare_machine.comp UnitBox.solveMachine).comp head_computes

theorem test_eq (p : Layout) (bs : List Bool) (q : UnitBox.Question)
    (eq : p.query bs = UnitBox.encode q) :
    test askBits p.encode bs = UnitBox.decideBox q := by
  change (UnitBox.solveBits (prepare (p.askInput bs))).head?.getD false = _
  rw [prepare_eq,eq,UnitBox.solve_eq]
  rfl

def programInput (p : Layout × ℕ) := input (p.1.encode,p.2)
noncomputable def decisions (p : Layout × ℕ) := answers askBits (p.1.encode,p.2)
noncomputable def machine : TM2ComputableInPolyTime programInput output decisions :=
  (run_machine askBits ask_machine).reencode _ _ (fun p => run_eq askBits (p.1.encode,p.2))

theorem decisions_polynomial :
    Nonempty (TM2ComputableInPolyTime programInput output decisions) := ⟨machine⟩

end Polylog.Exact.Votes.Layout
