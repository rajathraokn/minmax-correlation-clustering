import Polylog.ColumnModel
import Polylog.ColumnSize
import Polylog.JobSize

namespace Polylog.Shared.LP.Model
open Exact Exact.Votes Exact.Faces
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

def tableBits (r n h : ℕ) := queryLimit r n h + Clear.digits n h

def optimizerBits (r n h : ℕ) :=
  2*jobLimit r n h + 1 + Columns.tableLimit (tableBits r n h)

theorem table_bound {h : ℕ} (ht : D.DenseHeight m h) :
    (D.formTask m).table.encode.length ≤
      Columns.tableLimit (tableBits (D.dataRows m).length (Fintype.card (D.Col m)) h) := by
  let r := (D.dataRows m).length
  let n := Fintype.card (D.Col m)
  let b := tableBits r n h
  have le : (D.schedule m).length ≤ b :=
    (Nat.le_succ _).trans ((D.schedule_size m ht).trans (Nat.le_add_right _ _))
  have both : (prices (D.thresholdCap m)).length + (D.flags m).length ≤ b := by
    simpa only [schedule,offers,List.length_append,List.length_map] using le
  have rows : (D.flags m).length ≤ b := (Nat.le_add_left _ _).trans both
  have cols : (orderKeys (D.dataRows m)).length ≤ b := by
    rw [key_length]
    rw [flags_length] at rows
    exact (Nat.le_add_left _ _).trans rows
  have idx (i) : D.offset m i ≤ b :=
    (position_le (D.flags m) (D.thresholdCap m) i).trans both
  have cap : D.cap m ≤ 2^b :=
    (D.cap_bound m ht).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  exact (D.integral m).table_size (D.flagEnum m) (D.colEnum m) (D.offset m)
    rows cols idx (((D.integral m).peak_iff _).mp cap)

theorem optimizer_size {h : ℕ} (ht : D.DenseHeight m h) :
    (D.formTask m).encode.length ≤
      optimizerBits (D.dataRows m).length (Fintype.card (D.Col m)) h := by
  rw [Votes.Task.encode,pairBits_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (D.job_size m ht)) _)
    (D.table_bound m ht)

noncomputable def optimizerWork (r n h : ℕ) :=
  Votes.Task.machine.time.eval (optimizerBits r n h)

theorem optimizer_time {h : ℕ} (ht : D.DenseHeight m h) :
    Votes.Task.machine.time.eval (D.formTask m).encode.length ≤
      optimizerWork (D.dataRows m).length (Fintype.card (D.Col m)) h :=
  polynomial_monotone _ (D.optimizer_size m ht)

end Polylog.Shared.LP.Model
