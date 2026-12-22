import Polylog.DecideVotes

/-! Bound both branches at once by evaluating two masks. Their answers
need not be feasible. Only the lengths of the queries matter. -/
namespace Polylog.Exact.Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Fund.Packed

def Fits (b : ℕ) (c : Choice) :=
  c.index ≤ b ∧ c.yes.length ≤ 3*b+6 ∧ c.no.length ≤ 3*b+6

def cellBudget (b : ℕ) := 2*b*(2*(11*b+20)+2)

theorem cells_length {b : ℕ} (l : List Choice) (num : l.length ≤ 2*b)
    (small : ∀ c ∈ l, Fits b c) : (cells l).length ≤ cellBudget b := by
  have bound (w) (hw : w ∈ l.map cell) : w.length ≤ 11*b+20 := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,y,n⟩ := small c hc
    have d : c.index.size ≤ b := Nat.size_le.mpr (i.trans_lt Nat.lt_two_pow_self)
    rw [cell,WordList.Fold.length_pack,Nat.size_eq_bits_len]
    omega
  have h := UnitBox.fields_length (l.map cell) bound
  rw [fields_eq,List.length_map] at h
  exact h.trans (Nat.mul_le_mul_right _ num)

namespace Layout
variable (p : Layout)

theorem row_le (bs : List Bool) (c : Choice) (mem : c ∈ p.rows) :
    (chosen bs c).length ≤ (p.query bs).length := by
  have le := WordList.length_member_le_encode (List.mem_map_of_mem (f := chosen bs) mem)
  rw [query,List.length_append,List.length_append]
  omega

theorem row_fits {b : ℕ} (small : ∀ bs, (p.query bs).length ≤ b)
    (c : Choice) (mem : c ∈ p.rows) (i : c.index ≤ b) : Fits b c := by
  have n := (p.row_le [] c mem).trans (small _)
  have y := (p.row_le (List.replicate (b+1) true) c mem).trans (small _)
  have h : c.index < b+1 := Nat.lt_succ_of_le i
  simp [chosen,enabled,h] at n y
  exact ⟨i,by omega,by omega⟩

theorem price_size {b : ℕ} (small : ∀ bs, (p.query bs).length ≤ b) :
    p.header.length ≤ b ∧ p.price.length ≤ b := by
  have h := small []
  rw [query,List.length_append,List.length_append,WordList.length_cons,pairBits_length] at h
  dsimp only at h
  constructor <;> omega

theorem integer_length {b : ℕ} {z : ℤ} (hz : z.natAbs ≤ 2^b) :
    (rational (z:ℚ)).length ≤ 3*b+6 := by
  rw [rational_eq,← UnitBox.scalar_eq]
  exact UnitBox.scalar_length hz

theorem amount_fits {b : ℕ} {a : ℕ × ℕ} (i : a.1 ≤ b) (amt : a.2 ≤ 2^b) :
    Fits b (debit a) := by
  have y := integer_length (b := b) (z := -(a.2:ℤ)) (by simpa using amt)
  have n := integer_length (b := b) (z := 0) (by simp)
  exact ⟨i,by simpa [debit] using y,by simpa [debit] using n⟩

end Layout
end Polylog.Exact.Votes
