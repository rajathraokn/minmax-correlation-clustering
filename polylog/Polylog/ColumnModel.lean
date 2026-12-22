import Polylog.MachinePlan

namespace Polylog.Exact.Faces
variable {I K : Type} [DecidableEq I] [DecidableEq K]

def position (l : List (I ⊕ K)) (cap : ℕ) (i : I ⊕ K) :=
  (prices cap).length + l.idxOf i

theorem position_le (l : List (I ⊕ K)) (cap : ℕ) (i : I ⊕ K) :
    position l cap i ≤ (prices cap).length + l.length :=
  Nat.add_le_add_left List.idxOf_le_length _

end Polylog.Exact.Faces

namespace Polylog.Shared.LP.Model
open Exact Exact.Votes Exact.Faces
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

theorem flag_listing : Function.Bijective (D.flags m).get := by
  apply UnitBox.listing _ (D.covers m)
  rw [flags_length,Fintype.card_sum,Fintype.card_fin]

noncomputable def flagEnum := Equiv.ofBijective _ (D.flag_listing m)
noncomputable def colEnum := Equiv.ofBijective _ (D.key_bijective m)

def offset (i : D.Id m ⊕ D.Col m) :=
  position (D.flags m) (D.thresholdCap m) i

noncomputable def formTask : Votes.Task :=
  ⟨D.job m,(D.integral m).table (D.flagEnum m) (D.colEnum m) (D.offset m)⟩

def primal := (D.oneScan m).map (D.recoverByBird m)

def primalCode (x : Option (D.Col m → ℚ)) :=
  WordList.Find.optionEncode (x.map fun f =>
    RationalMatrix.rowEncode (fun j => f ((orderKeys (D.dataRows m)).get j)))

attribute [local irreducible] SavedBird.reconstruct Columns.assemble RationalMatrix.rowEncode

theorem answer_set (bs : List Bool) :
    let s := (replayMask (D.schedule m) (D.thresholdCap m) bs).1
    SavedBird.reconstruct (Columns.assemble (pairBits (code bs,(D.formTask m).table.encode))) =
      RationalMatrix.rowEncode (fun j => D.recoverByBird m s (D.colEnum m j)) := by
  have h := (replay_parts _ (D.flags_nodup m) (D.covers m) (D.thresholdCap m) bs).1
  simp only [recoverByBird_eq,formTask]
  apply Program.table_solution
  simpa only [schedule,offset,position] using h

attribute [local irreducible] Task.optimize Layout.decisions

theorem optimize_primal :
    Task.optimize (D.formTask m).encode = D.primalCode m (D.primal m) := by
  rw [Task.optimize_eq,primal,← accepted_eq]
  let a := Layout.decisions (D.job m)
  change (if a.1 then true :: SavedBird.reconstruct
    (Columns.assemble (pairBits (code a.2,(D.formTask m).table.encode))) else []) =
    D.primalCode m ((D.accepted m a).map (D.recoverByBird m))
  rw [answer_set,accepted]
  cases a.1 <;> rfl

theorem primal_result :
    Result (D.build m) D.price ((D.primal m).map (decode (D.dataRows m))) := by
  rw [primal,oneScan_eq,recoverByBird_eq]
  exact D.logCalls_spec m _ UnitBox.decideBox_correct

theorem primal_run :
    ((D.primal m).map (decode (D.dataRows m))).map D.output = D.run m :=
  D.runScan_eq m

theorem optimizer_steps :
    let x := (D.formTask m).encode
    Nonempty (Turing.TM2OutputsInTime Task.machine.program.machine x
      (some (D.primalCode m (D.primal m))) (Task.machine.time.eval x.length)) := by
  rw [← optimize_primal]
  exact ⟨Task.machine.outputs _⟩

end Polylog.Shared.LP.Model
