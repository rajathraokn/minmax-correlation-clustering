import Polylog.MachineBox
import Polylog.BeamTrace

/-! A sum of actual polynomial step allowances for the adaptive
questions sent to the unit-box machine. No hypothesis about the
feasibility or rank of any of the questions. This part of the cost
does not include preparing the questions or recovering a solution. -/
namespace Polylog.Exact.UnitBox
open OAI.MetricKMedianRecovery.BitMachine

def bitWork (p : Polynomial ℕ) (xs : List Word) :=
  (xs.map fun w => p.eval w.length).sum

theorem bitWork_le (p : Polynomial ℕ) {b l : ℕ} (xs : List Word)
    (len : xs.length ≤ l) (sz : ∀ w ∈ xs, w.length ≤ b) :
    bitWork p xs ≤ l*p.eval b := by
  apply le_trans _ (Nat.mul_le_mul_right (p.eval b) len)
  clear len
  induction xs with
  | nil => simp [bitWork]
  | cons w xs ih =>
    have step := polynomial_monotone p (sz w (List.mem_cons_self ..))
    have tail := ih (fun x hx => sz x (List.mem_cons_of_mem _ hx))
    rw [bitWork,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add tail step

end Polylog.Exact.UnitBox

namespace Polylog.Shared.LP.Model
open Exact UnitBox
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

noncomputable def questionWork (r n h : ℕ) :=
  queryLimit r n h * solveMachine.time.eval (bitsPerQuery r n h)

theorem decision_work {h : ℕ} (ht : D.DenseHeight m h) :
    let n := Fintype.card (D.Col m)
    let r := (D.dataRows m).length
    bitWork solveMachine.time (D.transcript m (reader solveBits)) ≤ questionWork r n h := by
  have b := D.transcript_size m h (reader solveBits) ht
  exact bitWork_le _ _ b.1 b.2.1

theorem question_steps {h : ℕ} (ht : D.DenseHeight m h) :
    let n := Fintype.card (D.Col m)
    let r := (D.dataRows m).length
    let T := solveMachine.time
    ((D.questions m).map fun q => T.eval (UnitBox.encode q).length).sum ≤ questionWork r n h ∧
    ∀ q ∈ D.questions m, Nonempty (Turing.TM2OutputsInTime solveMachine.program.machine
      (UnitBox.encode q) (some [decideBox q]) (T.eval (UnitBox.encode q).length)) := by
  refine ⟨?_,fun q _ => decision_steps q⟩
  have le := D.decision_work m ht
  rw [transcript_eq,← questions_encode,bitWork,List.map_map] at le
  exact le

end Polylog.Shared.LP.Model
