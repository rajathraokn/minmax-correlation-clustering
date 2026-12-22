import Polylog.FlagData

/-! Read the same list of tagged rows for each column. The recovery
table uses the original integers, before box rescaling. -/
namespace Polylog.Exact.Dense.Instance
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open Votes
open UnitBox (Word)

variable (p : Instance)

noncomputable def toggle (i : p.F) (z : ℤ) :=
  WordList.Fold.pack (p.position i).bits (BinaryRational.encode z) (BinaryRational.encode 0)

noncomputable def column (j : p.K) := series p.f (fun i => p.toggle i (p.P.left i j))
noncomputable def targets := series p.f (fun i => p.toggle i (p.P.right i))

theorem toggle_eq (a : p.F → ℤ) :
    series p.f (fun i => p.toggle i (a i)) =
      cells (Columns.switches p.f p.position a) := by
  rw [series,cells,Columns.switches,List.map_ofFn]
  rfl

theorem targets_build : Builds integralData targets := by
  unfold targets
  refine tagged_flags.visit (Builds.const integralData []) ?_
  let key := fun q : Sigma F => (q.1.position q.2).bits
  let val := fun q : Sigma F => q.1.flagRow q.2
  have item := Builds.right (fun _ : Sigma F => []) (fun q => pairBits (key q,val q))
  have rhs : Builds _ (fun q : Sigma F =>
      BinaryRational.encode (q.1.P.right q.2:ℚ)) :=
    item.snd.next discardPrefix_computes (fun _ => discardPrefix_pairBits ..)
  exact item.fst.pack rhs (Builds.const _ _)

abbrev EachCol := Sigma K
noncomputable def colContext (u : EachCol) :=
  pairBits (series u.1.f u.1.tagged,(address u.1.e u.2).bits)

theorem one_column : Builds colContext (fun u => u.1.column u.2) := by
  have rows := Builds.left (fun u : EachCol => series u.1.f u.1.tagged)
    (fun u => (address u.1.e u.2).bits)
  have idx := Builds.right (fun u : EachCol => series u.1.f u.1.tagged)
    (fun u => (address u.1.e u.2).bits)
  unfold column
  refine rows.visit idx ?_
  let Y := Σ u : EachCol, u.1.F
  let key := fun q : Y => (q.1.1.position q.2).bits
  let val := fun q : Y => q.1.1.flagRow q.2
  let k := fun q : Y => (address q.1.1.e q.1.2).bits
  let tag := fun q : Y => pairBits (key q,val q)
  let src := fun q : Y => pairBits (k q,tag q)
  have item := Builds.right k tag
  have pos : Builds src key := item.fst (a := key) (b := val)
  have row : Builds src val := item.snd (a := key) (b := val)
  have coeff : Builds src (fun q => vector q.1.1.e (fun j => (q.1.1.P.left q.2 j:ℚ))) :=
    row.next extractPrefix_computes (fun _ => extractPrefix_pairBits ..)
  have entry := coeff.get (j := fun q => q.1.2) (Builds.left k tag)
  exact pos.pack entry (Builds.const _ _)

theorem columns_build : Builds integralData (fun p => series p.e p.column) :=
  readPrice.positions.visit tagged_flags one_column

theorem table_eq :
    pairBits (series p.e p.column,p.targets) = (p.D.formTask p.m).table.encode := by
  have cols : series p.e p.column =
      WordList.encode (List.ofFn fun j => cells (Columns.switches p.f p.position
        (fun i => p.P.left i (p.e j)))) := by
    rw [series]
    exact congrArg WordList.encode (congrArg List.ofFn
      (funext fun j => p.toggle_eq (fun i => p.P.left i (p.e j))))
  rw [cols,targets,toggle_eq]
  simp only [Shared.LP.Model.formTask,Faces.Program.table,Columns.encode,List.map_ofFn]
  rfl

theorem table_build :
    Builds integralData (fun p => (p.D.formTask p.m).table.encode) :=
  (columns_build.pair targets_build).change table_eq

end Polylog.Exact.Dense.Instance
