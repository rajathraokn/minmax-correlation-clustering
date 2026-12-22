import Polylog.ColumnRead
import Polylog.LayoutSize

namespace Polylog.Exact.Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

structure Task where
  job : Layout × ℕ
  table : Columns

namespace Task

def encode (t : Task) := pairBits (Layout.programInput t.job,t.table.encode)

noncomputable def askAll (x : Word) :=
  pairBits (run Layout.askBits (extractPrefix x),discardPrefix x)

def success (x : Word) :=
  (extractPrefix (extractPrefix x)).head?.getD false

def arguments (x : Word) :=
  pairBits (discardPrefix (extractPrefix x),discardPrefix x)

noncomputable def obtainRow : Word → Word :=
  SavedBird.reconstruct ∘ Columns.assemble ∘ arguments

noncomputable def collect (x : Word) :=
  if success x then true :: obtainRow x else []

noncomputable def optimize : Word → Word := collect ∘ askAll

attribute [local irreducible] pairBits run SavedBird.reconstruct Columns.assemble

noncomputable def all_machine : PolyComputes askAll :=
  (extractPrefix_computes.comp (run_machine Layout.askBits Layout.ask_machine)).pair
    discardPrefix_computes
noncomputable def success_machine : PolyComputes (fun x => [success x]) :=
  (extractPrefix_computes.comp extractPrefix_computes).comp head_computes
noncomputable def arguments_machine : PolyComputes arguments :=
  (extractPrefix_computes.comp discardPrefix_computes).pair discardPrefix_computes
noncomputable def row_machine : PolyComputes obtainRow :=
  (arguments_machine.comp Columns.assemble_machine).comp SavedBird.reconstruct_machine
noncomputable def collect_machine : PolyComputes collect :=
  success_machine.cond (row_machine.comp (WordOperations.prefix_computes true)) (const_computes [])
noncomputable def machine : PolyComputes optimize :=
  all_machine.comp collect_machine

theorem askAll_eq (t : Task) :
    askAll t.encode = pairBits (output (Layout.decisions t.job),t.table.encode) := by
  rw [askAll,encode,extractPrefix_pairBits,discardPrefix_pairBits,Layout.programInput,run_eq]
  rfl

theorem collect_eq (a : Bool × List Bool) (p : Columns) :
    collect (pairBits (output a,p.encode)) =
      if a.1 then true :: SavedBird.reconstruct (Columns.assemble (pairBits (code a.2,p.encode)))
      else [] := by
  simp only [collect,success,output,extractPrefix_pairBits,discardPrefix_pairBits,obtainRow,
    Function.comp_apply,arguments,List.head?_cons,Option.getD_some]

theorem optimize_eq (t : Task) :
    let a := Layout.decisions t.job
    optimize t.encode =
      if a.1 then true :: SavedBird.reconstruct
        (Columns.assemble (pairBits (code a.2,t.table.encode))) else [] := by
  rw [optimize,Function.comp_apply,askAll_eq,collect_eq]

theorem polynomial : Nonempty (Turing.TM2ComputableInPolyTime id id optimize) :=
  ⟨machine.toTM2⟩

end Task
end Polylog.Exact.Votes
