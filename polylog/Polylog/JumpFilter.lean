import Polylog.RowTimes

/-! Filter the original times by membership in the list of first hits. This orders the result and collapses simultaneous hits without sorting words. -/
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

noncomputable def keepTime (x : Word) :=
  let i := discardPrefix x
  if Agree.absent (pairBits (true :: i,extractPrefix x)) then [] else WordList.cons i []

noncomputable def keepTime_machine : PolyComputes keepTime :=
  let i := discardPrefix_computes
  let absent := after ((prepend true i).pair extractPrefix_computes) Agree.absent_machine
  absent.cond (const_computes []) (WordList.cons_computes i (const_computes []))

theorem flat_filter {A : Type} (l : List A) (p : A → Bool) :
    (l.flatMap fun i => if p i then [i] else []) = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h,ih]

theorem filter_eq (keys : List Word) (T : Finset ℕ)
    (cover : ∀ i, true :: i.bits ∈ keys ↔ i ∈ T)
    (n : ℕ) (bounded : ∀ i ∈ T, i ≤ n) :
    collect keepTime (WordList.encode keys) (listKey Nat.bits (List.range (n+1))) =
      listKey Nat.bits T.sort := by
  let p (i : ℕ) := decide (i ∈ T)
  have e := collect_eq (f := keepTime) (c := WordList.encode keys)
    (List.range (n+1)) Nat.bits Nat.bits (fun i => if p i then [i] else []) (by
      intro i _
      simp only [keepTime,extractPrefix_pairBits,discardPrefix_pairBits,Agree.absent_eq,
        cover,p]
      by_cases h : i ∈ T <;> simp [h,WordList.encode])
  rw [flat_filter,sorted_hits T n bounded] at e
  exact e

variable {V A : Type} [LinearOrder V] (T : Finset V) (B : Finset A)
    (f : ℕ → V × A → ℚ) (b : ℕ) (z : ℚ) (n : ℕ)

theorem inside_eq :
    collect keepTime (setKey (fun v => timeWord (crossing B f b z n v)) T)
      (listKey Nat.bits (List.range (n+1))) =
      listKey Nat.bits (changes T B f b z n).sort := by
  refine filter_eq _ _ ?_ _ (jump_time _ _)
  intro i
  simp only [List.mem_map,Finset.mem_sort,timeWord_eq,changes_iff]

end Polylog.Exact.MarkBits
