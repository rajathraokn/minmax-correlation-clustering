import Polylog.EpochTag

/-! Find the first occurrence of the last stamp. Repeated stamps need no special handling. This identity does not require the clock to be monotone. -/
namespace Polylog.Exact.EpochBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (index index_machine index_eq mul mul_eq mul_machine scale scale_eq scale_machine)
open BinaryRational (floorWords floorWords_encode floorWords_computes addWords addWords_pair
  addWords_computes divWords_pair divWords_computes)
open Fund.Packed.Numeric (divide)
open WordList.Fold

theorem first_le (xs : List ℕ) {i : ℕ} (h : i < xs.length) :
    xs.idxOf xs[i] ≤ i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h' : i < xs.length := Nat.lt_of_succ_lt_succ h
      rw [List.getElem_cons_succ]
      by_cases e : a = xs[i]
      · simp [e]
      · rw [List.idxOf_cons_ne xs e]
        exact Nat.succ_le_succ (ih h')

def stamps (f : ℕ → ℕ) (n : ℕ) := (List.range (n+1)).map f

theorem hit (f : ℕ → ℕ) (n : ℕ) : f n ∈ stamps f n :=
  List.mem_map.mpr ⟨n,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩

theorem recent_index (f : ℕ → ℕ) (n : ℕ) :
    (stamps f n).idxOf (f n) = Motion.recent f n := by
  have len : (stamps f n).length = n+1 := by rw [stamps,List.length_map,List.length_range]
  have atTime (i : ℕ) (h : i < (stamps f n).length) : (stamps f n)[i] = f i := by
    simp only [stamps,List.getElem_map,List.getElem_range]
  obtain ⟨le,eq⟩ := Motion.recent_spec f n
  apply le_antisymm
  · have h : Motion.recent f n < (stamps f n).length := by omega
    have r := first_le _ h
    rw [atTime,eq] at r
    exact r
  · have h := List.idxOf_lt_length_iff.mpr (hit f n)
    exact Motion.recent_le f n (by omega) ((atTime _ h).symm.trans (List.getElem_idxOf h))

noncomputable def recentWord (w : Word) :=
  index (WordList.head (WordList.reverse w)) w

noncomputable def recentWord_machine : PolyComputes recentWord :=
  index_machine (after WordList.reverse_computes WordList.head_computes) id_computes

theorem recentWord_eq (f : ℕ → ℕ) (n : ℕ) :
    recentWord (listKey Nat.bits (stamps f n)) = (Motion.recent f n).bits := by
  have e : WordList.head (WordList.reverse (listKey Nat.bits (stamps f n))) = (f n).bits := by
    rw [listKey,stamps,List.range_succ,List.map_append,List.map_append,List.map_singleton,
      List.map_singleton,WordList.reverse_encode,List.reverse_append,List.reverse_singleton,
      List.singleton_append,WordList.encode,WordList.head_cons]
  rw [recentWord,e,index_eq Nat.bits bits_injection (hit f n),recent_index]

end Polylog.Exact.EpochBits
