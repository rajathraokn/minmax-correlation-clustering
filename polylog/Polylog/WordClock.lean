import Polylog.WordDot

namespace Polylog.Fund.Packed.Numeric
open Turing OAI.MetricKMedianRecovery
open Exact.UnitBox (Word)
open OAI.MetricKMedianRecovery.BitMachine

noncomputable def clockPair (x : Word) : Word := pairBits (rational 2,sumWords x)
noncomputable def clockWords : Word → Word := BinaryRational.mulWords ∘ clockPair

noncomputable def clockPair_machine : PolyComputes clockPair :=
  PolyComputes.pair (f := fun _ => rational 2) (g := sumWords)
    (const_computes (rational 2)) sum_machine

noncomputable def clock_machine : PolyComputes clockWords :=
  PolyComputes.comp (f := clockPair) (g := BinaryRational.mulWords)
    clockPair_machine BinaryRational.mulWords_computes

theorem clock_correct (v : Array ℚ) : clockWords (arrayWord v) = rational (2*v.toList.sum) := by
  rw [clockWords,Function.comp_apply,clockPair,scalars_eq,sum_correct]
  exact BinaryRational.mulWords_pair _ _

noncomputable def doubleSum :
    TM2ComputableInPolyTime arrayWord rational (fun v => 2*v.toList.sum) :=
  clock_machine.reencode _ _ clock_correct

theorem clock_value {I : Type} [DecidableEq I] (xs : List I) (unique : xs.Nodup) (q : I → ℚ) :
    clockWords (arrayWord (xs.map q).toArray) = rational (Grid.value xs.toFinset q) := by
  rw [clock_correct,List.toList_toArray,Grid.value,List.sum_toFinset q unique]

theorem aggregates :
    Nonempty (TM2ComputableInPolyTime arrayWord rational (fun v => v.toList.sum)) ∧
    Nonempty (TM2ComputableInPolyTime arrayWord rational (fun v => 2*v.toList.sum)) ∧
    Nonempty (TM2ComputableInPolyTime pairArrays rational inner) :=
  ⟨⟨arraySum⟩,⟨doubleSum⟩,⟨dotProduct⟩⟩

end Polylog.Fund.Packed.Numeric
