import Polylog.ChoiceSize

namespace Polylog.Exact.Votes
open OAI.MetricKMedianRecovery.BitMachine

theorem blanks_length (n : ℕ) : (WordList.encode (blanks n)).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold blanks at *
    rw [List.replicate_succ,WordList.encode,WordList.length_cons,List.length_nil,ih]
    omega

namespace Layout
variable (p : Layout)

def Budgeted (b : ℕ) :=
  p.cap ≤ 2^b ∧ p.rows.length ≤ 2*b ∧ p.amounts.length ≤ 2*b ∧
  (∀ c ∈ p.rows, c.index ≤ b) ∧ (∀ a ∈ p.amounts, a.1 ≤ b ∧ a.2 ≤ 2^b) ∧
  ∀ bs, (p.query bs).length ≤ b

def inputLimit (b : ℕ) := 24*b + 6*cellBudget b + 34

theorem program_size {b n : ℕ} (h : p.Budgeted b) (le : n ≤ b) :
    (programInput (p,n)).length ≤ inputLimit b := by
  obtain ⟨cap,rows,costs,addr,debits,small⟩ := h
  obtain ⟨head,charge⟩ := p.price_size small
  have ncap : (Fund.Packed.rational p.cap).length ≤ 3*b+6 := by
    simpa using integer_length (b := b) (z := p.cap) (by simpa using cap)
  have r := cells_length p.rows rows (fun c h => p.row_fits small c h (addr c h))
  have a := cells_length (b := b) (p.amounts.map debit) (by rwa [List.length_map]) (by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact amount_fits (debits a ha).1 (debits a ha).2)
  simp only [programInput,input,encode,WordList.Fold.length_pack,blanks_length,List.length_nil,
    inputLimit]
  omega

end Layout
end Polylog.Exact.Votes
