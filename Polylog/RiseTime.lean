import Polylog.TrackRun

/-! A jump is the first time some row enters a growing marked set. Search for that time separately for each row. -/
namespace Polylog.Exact.MarkBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Motion
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open TrackBits (restrictVector restrictVector_eq restrictVector_machine number_range)
open WordList.Fold

theorem found_at (p : ℕ → Bool) (n i : ℕ) :
    (List.range (n+1)).find? p = some i ↔
      i ≤ n ∧ p i = true ∧ ∀ j < i, p j = false := by
  rw [List.find?_eq_some_iff_getElem]
  simp only [List.length_range,List.getElem_range,Bool.not_eq_eq_eq_not,Bool.not_true]
  constructor
  · rintro ⟨hit,k,hk,rfl,earlier⟩
    exact ⟨Nat.le_of_lt_succ hk,hit,earlier⟩
  · rintro ⟨hi,hit,earlier⟩
    exact ⟨hit,i,Nat.lt_succ_of_le hi,rfl,earlier⟩

variable {V : Type} (M : ℕ → Finset V)

theorem jump_iff (n i : ℕ) :
    i ∈ jumps M n ↔ 0 < i ∧ i ≤ n ∧ (M (i-1)).card < (M i).card := by
  induction n with
  | zero =>
    simp only [jumps,Finset.notMem_empty, false_iff]
    omega
  | succ n ih =>
    rw [jumps]
    by_cases h : i = n+1
    · subst i
      have no : n+1 ∉ jumps M n := fun m => (Nat.lt_irrefl n) (jump_time M n _ m)
      split <;> simp_all
    · have eq : i ≤ n+1 ↔ i ≤ n := by omega
      split <;> simp only [Finset.mem_insert,h,false_or,ih,eq]

theorem rise_iff (mono : Monotone M) (i : ℕ) :
    (M i).card < (M (i+1)).card ↔ ∃ v ∈ M (i+1), v ∉ M i := by
  constructor
  · intro lt
    by_contra no
    apply (not_le_of_gt lt)
    apply Finset.card_le_card
    intro v hv
    by_contra hn
    exact no ⟨v,hv,hn⟩
  · rintro ⟨v,hv,no⟩
    exact Finset.card_lt_card ⟨mono (Nat.le_succ i),fun h => no (h hv)⟩

end Polylog.Exact.MarkBits
