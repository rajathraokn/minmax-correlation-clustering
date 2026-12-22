import Polylog.RiseTime

/-! One search per row suffices. Simultaneous hits create only one event and a strict test never fires at time zero. -/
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

variable {V A : Type} (T : Finset V) (B : Finset A) (f : ℕ → V × A → ℚ) (b : ℕ) (z : ℚ)

def hit (v : V) (i : ℕ) :=
  decide ((b:ℚ)*z^2/10000 < ∑ a ∈ B, (f i (v,a)-f 0 (v,a))^2)

def crossing (n : ℕ) (v : V) := (List.range (n+1)).find? (hit B f b z v)

theorem hit_zero (v : V) : hit B f b z v 0 = false := by
  have nn : (0:ℚ) ≤ b*z^2/10000 := by positivity
  simp [hit,not_lt.mpr nn]

theorem marked_iff (v : V) (n : ℕ) :
    v ∈ marked T B f n b z ↔ v ∈ T ∧ ∃ i ≤ n, hit B f b z v i = true := by
  simp only [marked,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,hit,decide_eq_true_eq]

theorem new_mark (v : V) (i : ℕ) :
    v ∈ marked T B f (i+1) b z ∧ v ∉ marked T B f i b z ↔
    v ∈ T ∧ hit B f b z v (i+1) = true ∧ ∀ j < i+1, hit B f b z v j = false := by
  rw [marked_iff,marked_iff]
  constructor
  · rintro ⟨⟨hv,k,hk,ok⟩,no⟩
    have e : k = i+1 := by
      by_contra ne
      exact no ⟨hv,k,by omega,ok⟩
    subst k
    exact ⟨hv,ok,fun j hj => Bool.eq_false_iff.mpr fun h =>
      no ⟨hv,j,Nat.le_of_lt_succ hj,h⟩⟩
  · rintro ⟨hv,ok,before⟩
    refine ⟨⟨hv,i+1,le_rfl,ok⟩,?_⟩
    rintro ⟨_,j,hj,h⟩
    rw [before j (Nat.lt_succ_of_le hj)] at h
    contradiction

theorem changes_iff (n i : ℕ) :
    i ∈ changes T B f b z n ↔ ∃ v ∈ T, crossing B f b z n v = some i := by
  rw [changes,jump_iff]
  cases i with
  | zero => simp [crossing,hit_zero]
  | succ i =>
    have mono : Monotone (fun k => marked T B f k b z) := fun _ _ h => marked_grows h
    simp only [Nat.add_sub_cancel,Nat.succ_pos,true_and,rise_iff _ mono]
    constructor
    · rintro ⟨hi,v,hv,no⟩
      obtain ⟨mem,ok,early⟩ := (new_mark T B f b z v i).mp ⟨hv,no⟩
      exact ⟨v,mem,(found_at _ _ _).mpr ⟨hi,ok,early⟩⟩
    · rintro ⟨v,mem,h⟩
      obtain ⟨hi,ok,early⟩ := (found_at _ _ _).mp h
      exact ⟨hi,v,(new_mark T B f b z v i).mpr ⟨mem,ok,early⟩⟩

end Polylog.Exact.MarkBits
