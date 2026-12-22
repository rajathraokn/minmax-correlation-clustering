import Polylog.ColumnRead
import Polylog.ChoiceSize

namespace Polylog.Exact.Votes.Columns
open Fund.Packed
variable {R : Type} {m b : ℕ} (d : Fin m ≃ R) (pos : R → ℕ)

theorem switch_length (small : m ≤ b) (index : ∀ i, pos i ≤ b)
    (a : R → ℤ) (bound : ∀ i, |a i| ≤ ((2^b:ℕ):ℤ)) :
    (cells (switches d pos a)).length ≤ cellBudget b := by
  apply cells_length
  · rw [switches,List.length_ofFn]
    omega
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    have le : (a (d i)).natAbs ≤ 2^b :=
      Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact bound _)
    have z := Layout.integer_length (b := b) (z := 0) (by simp)
    exact ⟨index _,Layout.integer_length le,by simpa using z⟩

def tableLimit (b : ℕ) := 2*(b*(2*cellBudget b+2))+1+cellBudget b

end Polylog.Exact.Votes.Columns

namespace Polylog.Exact.Faces.Program
open Votes OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] {m n b : ℕ}
    (P : Program I K) (d : Fin m ≃ I ⊕ K) (e : Fin n ≃ K) (pos : I ⊕ K → ℕ)

theorem table_size (rows : m ≤ b) (cols : n ≤ b) (index : ∀ i, pos i ≤ b)
    (ht : P.Small (2^b)) : (P.table d e pos).encode.length ≤ Columns.tableLimit b := by
  have cap (j : Fin n) (i : I ⊕ K) : |P.left i (e j)| ≤ ((2^b:ℕ):ℤ) := by
    simpa [matrix] using ht.matrix Finset.univ i (e j)
  have rhs (i : I ⊕ K) : |P.right i| ≤ ((2^b:ℕ):ℤ) := by
    simpa [target] using ht.target Finset.univ i
  have l := Columns.switch_length d pos rows index P.right rhs
  have r := UnitBox.fields_ofFn (fun j => cells (Columns.switches d pos fun i => P.left i (e j)))
    (fun j : Fin n => Columns.switch_length d pos rows index _ (cap j))
  rw [Fund.Packed.fields_eq] at r
  have bound := r.trans (Nat.mul_le_mul_right _ cols)
  simp only [table,Columns.encode,pairBits_length,List.map_ofFn,Function.comp_def,Columns.tableLimit]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bound) _) l

end Polylog.Exact.Faces.Program
