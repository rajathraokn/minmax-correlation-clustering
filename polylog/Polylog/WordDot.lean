import Polylog.WordSum

/-! A zip truncates to the shorter list, so this also specifies the
machine on inputs with unequal lengths. The composition follows
the rational dot-product argument in the earlier PLumen proof. -/
namespace Polylog.Fund.Packed.Numeric
open Turing OAI.MetricKMedianRecovery
open Exact.UnitBox (Word)
open OAI.MetricKMedianRecovery.BitMachine

def multiply : Word → Word := BinaryRational.mulWords ∘ discardPrefix
noncomputable def multiply_machine : PolyComputes multiply :=
  discardPrefix_computes.comp BinaryRational.mulWords_computes

noncomputable def products : Word → Word :=
  WordList.mapWith multiply ∘ (fun x => pairBits ([],x))

noncomputable def products_machine : PolyComputes products :=
  IntegerArray.prefixEmpty_computes.comp (WordList.mapWith_computes multiply_machine)

def rowPairs (xs : List (ℚ × ℚ)) := WordList.encode (xs.map twoRats)

theorem products_correct (xs : List (ℚ × ℚ)) :
    products (rowPairs xs) = scalars (xs.map fun p => p.1*p.2) := by
  simp only [products,Function.comp_apply,rowPairs,WordList.mapWith_encode,scalars,List.map_map,
    Function.comp_def,multiply,discardPrefix_pairBits,twoRats,rational_eq,
    BinaryRational.mulWords_pair]

def pairArrays (p : Array ℚ × Array ℚ) := pairBits (arrayWord p.1,arrayWord p.2)
def inner (p : Array ℚ × Array ℚ) :=
  ((p.1.toList.zip p.2.toList).map fun x => x.1*x.2).sum

noncomputable def dotWords : Word → Word := (sumWords ∘ products) ∘ WordList.Zip.run
noncomputable def dot_machine : PolyComputes dotWords :=
  PolyComputes.comp (f := WordList.Zip.run) (g := sumWords ∘ products)
    WordList.Zip.run_computes (PolyComputes.comp (f := products) (g := sumWords)
      products_machine sum_machine)

theorem zip_correct (p : Array ℚ × Array ℚ) :
    WordList.Zip.run (pairArrays p) = rowPairs (p.1.toList.zip p.2.toList) := by
  simp only [pairArrays,scalars_eq,scalars,WordList.Zip.run_encode,List.zip_map,rowPairs,
    List.map_map,Function.comp_def,Prod.map]
  rfl

theorem dot_correct (p : Array ℚ × Array ℚ) : dotWords (pairArrays p) = rational (inner p) := by
  simp only [dotWords,Function.comp_apply,zip_correct,products_correct,sum_correct,inner]

noncomputable def dotProduct : TM2ComputableInPolyTime pairArrays rational inner :=
  dot_machine.reencode _ _ dot_correct

end Polylog.Fund.Packed.Numeric
