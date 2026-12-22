import Polylog.EventStore

/-! Extend the binary cutoff pass to arbitrary record lists. Larger cutoffs give an empty suffix. -/
namespace Polylog.Exact.EventBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open FlatNet (chunk fresh resize)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

def dated (p : Word × ℕ) := pairBits (p.1,p.2.bits)

theorem number_list (l : List Word) :
    JointBits.numbered (WordList.encode l) = listKey dated (l.zip (List.range l.length)) := by
  rw [JointBits.numbered,WordList.Indices.run_encode,WordList.Zip.run_encode,listKey,
    List.range_eq_range']
  apply congrArg WordList.encode
  generalize 0 = i
  induction l generalizing i with
  | nil => rfl
  | cons w l ih =>
    simp only [List.length_cons,List.range'_succ,List.map_cons,List.zip_cons_cons,ih]
    rfl

def eligible (cut : ℕ) (p : Word × ℕ) := if cut ≤ p.2 then [p.1] else []

theorem eligible_eq (l : List Word) (cut i : ℕ) :
    (l.zip (List.range' i l.length)).flatMap (eligible cut) = l.drop (cut-i) := by
  induction l generalizing i with
  | nil => simp
  | cons w l ih =>
    rw [List.length_cons,List.range'_succ,List.zip_cons_cons,List.flatMap_cons,ih]
    by_cases h : cut ≤ i
    · simp [eligible,h,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (Nat.le_succ_of_le h)]
    · rw [show cut-i = cut-(i+1)+1 by omega,List.drop_succ_cons]
      simp [eligible,h]

theorem drop_eq (l : List Word) (s : ℕ) :
    TrackBits.slice s.bits (WordList.encode l) = WordList.encode (l.drop s) := by
  rw [TrackBits.slice,number_list]
  have e := collect_eq (f := TrackBits.sliceCell) (c := s.bits) (l.zip (List.range l.length))
    dated id (eligible s) (by
      rintro ⟨w,i⟩ _
      change TrackBits.sliceCell (pack s.bits w i.bits) = _
      simp only [TrackBits.sliceCell,items_pack,accum_pack,context_pack,BinaryArithmetic.value_bits,
        decide_eq_true_eq,eligible]
      split <;> rfl)
  rw [List.range_eq_range',eligible_eq,Nat.sub_zero,List.map_id] at e
  rw [List.range_eq_range']
  exact e

end Polylog.Exact.EventBits
