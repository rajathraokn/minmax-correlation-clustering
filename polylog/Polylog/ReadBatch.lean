import Polylog.TimeRead

namespace Polylog.Fund.Packed.TimeRead
open Turing Exact.UnitBox OAI.MetricKMedianRecovery
open OAI.MetricKMedianRecovery.BitMachine
variable {I : Type} {order : List I}

theorem answer_nonempty (s : Saved order) : answerWord s ≠ [] := by
  cases s <;> simp [answerWord]

abbrev RowsQuery (order : List I) := (n : ℕ) × Batch order n × ℕ

def batchInput (p : RowsQuery order) := pairBits (p.2.2.bits,batchWord p.2.1)

def rowAt (p : RowsQuery order) : Saved order :=
  p.2.1.rows[min p.2.2 p.1]'(by
    rw [p.2.1.size]
    exact Nat.lt_succ_of_le (min_le_right ..))

theorem batch_correct (p : RowsQuery order) :
    read (batchInput p) = answerWord (rowAt p) :=
  read_rows answerWord answer_nonempty _ _ _ p.2.1.size

noncomputable def batch_access (order : List I) :
    TM2ComputableInPolyTime (batchInput (order := order)) answerWord rowAt :=
  read_machine.reencode batchInput answerWord batch_correct

theorem batch_polynomial (order : List I) :
    Nonempty (TM2ComputableInPolyTime (batchInput (order := order)) answerWord rowAt) :=
  ⟨batch_access _⟩

theorem row_get [DecidableEq I] (all : ∀ i, i ∈ order) (p : RowsQuery order) :
    unpack all (rowAt p) = p.2.1.get all p.2.2 := rfl

end Polylog.Fund.Packed.TimeRead
