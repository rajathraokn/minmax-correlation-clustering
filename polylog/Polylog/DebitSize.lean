import Polylog.DebitStep

namespace Polylog.Exact.Votes.Debit
open OAI.MetricKMedianRecovery.BitMachine
open WordList.Fold Faces

theorem lengths (cap : ℕ) : cap.bits.length = Nat.clog 2 (cap+1) := by
  rw [Nat.size_eq_bits_len]
  apply le_antisymm
  · exact Nat.size_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _)
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_size_self _)

theorem partial_sum (n r : ℕ) : (discounts n r).sum ≤ r := by
  induction n generalizing r with
  | zero => simp [discounts]
  | succ n ih =>
    rw [discounts,List.sum_cons]
    have := ih (r/2)
    omega

theorem choices_size (n r b : ℕ) (hn : n ≤ b) (hr : r ≤ 2^b) :
    (cells (debits 0 (discounts n r))).length ≤ cellBudget b := by
  apply cells_length
  · rw [debits,List.length_map,amounts,List.length_map,List.length_zipIdx,discounts_size]
    omega
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    have le := amounts_le ha
    rw [discounts_size] at le
    exact Layout.amount_fits (le.1.trans hn) (le.2.trans ((partial_sum n r).trans hr))

def room (b : ℕ) := 4*b + cellBudget b + 2

theorem frame_bound (r n : ℕ) (le : n ≤ r.bits.length) :
    ((blanks n).foldl (operation one []) (frame 0 r [])).length ≤ room r.bits.length := by
  obtain ⟨t,ht,eq⟩ := fold_eq n 0 r []
  have hr : r < 2^r.bits.length := by rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self _
  have cs := choices_size n r r.bits.length le hr.le
  have i : n.size ≤ r.bits.length := Nat.size_le.mpr (le.trans_lt Nat.lt_two_pow_self)
  have k : t.size ≤ r.bits.length := Nat.size_le.mpr (ht.trans_lt hr)
  rw [eq,Nat.zero_add,List.nil_append,frame,length_pack,Nat.size_eq_bits_len,
    Nat.size_eq_bits_len,room]
  omega

end Polylog.Exact.Votes.Debit
