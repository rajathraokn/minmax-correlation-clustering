import Polylog.TapeRat
import Polylog.RationalWord

/-! Explicit polynomial-time machines for the rational encoding used
in history arrays. Subtraction and division adapt the previous
upper-bound implementation's PWord compositions. -/
namespace Polylog.Fund.Packed
open Turing OAI.MetricKMedianRecovery
open Exact.UnitBox (Word)
open OAI.MetricKMedianRecovery.BitMachine

theorem rational_eq (x : ℚ) : rational x = BinaryRational.encode x := rfl
theorem decode_rational (x : ℚ) : BinaryRational.decode (rational x) = x :=
  BinaryRational.decode_encode x

theorem rational_unique : Function.Injective rational :=
  Function.LeftInverse.injective decode_rational

def twoRats (p : ℚ × ℚ) := pairBits (rational p.1,rational p.2)

namespace Numeric
open BinaryRational
def minusArg (x : Word) := pairBits (extractPrefix x,negWords (discardPrefix x))
def inverseArg (x : Word) := pairBits (extractPrefix x,invWords (discardPrefix x))
def sub : Word → Word := addWords ∘ minusArg
def divide : Word → Word := mulWords ∘ inverseArg

noncomputable def minusArg_machine : PolyComputes minusArg :=
  extractPrefix_computes.pair (discardPrefix_computes.comp negWords_computes)

noncomputable def inverseArg_machine : PolyComputes inverseArg :=
  extractPrefix_computes.pair (discardPrefix_computes.comp invWords_computes)

noncomputable def sub_machine : PolyComputes sub :=
  minusArg_machine.comp addWords_computes

noncomputable def divide_machine : PolyComputes divide :=
  inverseArg_machine.comp mulWords_computes

theorem sub_correct (p : ℚ × ℚ) : sub (twoRats p) = rational (p.1-p.2) := by
  simp only [sub,Function.comp_apply,minusArg,twoRats,rational_eq,extractPrefix_pairBits,
    discardPrefix_pairBits,negWords_encode,addWords_pair,sub_eq_add_neg]

theorem divide_correct (p : ℚ × ℚ) : divide (twoRats p) = rational (p.1/p.2) := by
  simp only [divide,Function.comp_apply,inverseArg,twoRats,rational_eq,extractPrefix_pairBits,
    discardPrefix_pairBits,invWords_encode,mulWords_pair,div_eq_mul_inv]

noncomputable def subtraction :
    TM2ComputableInPolyTime twoRats rational (fun p => p.1-p.2) :=
  sub_machine.reencode twoRats rational sub_correct

noncomputable def division :
    TM2ComputableInPolyTime twoRats rational (fun p => p.1/p.2) :=
  divide_machine.reencode twoRats rational divide_correct

theorem primitives :
    Nonempty (TM2ComputableInPolyTime twoRats rational (fun p => p.1+p.2)) ∧
    Nonempty (TM2ComputableInPolyTime twoRats rational (fun p => p.1-p.2)) ∧
    Nonempty (TM2ComputableInPolyTime twoRats rational (fun p => p.1*p.2)) ∧
    Nonempty (TM2ComputableInPolyTime twoRats rational (fun p => p.1/p.2)) ∧
    Nonempty (TM2ComputableInPolyTime twoRats (fun b => [b]) (fun p => decide (p.1 ≤ p.2))) :=
  ⟨⟨addition⟩,⟨subtraction⟩,⟨multiplication⟩,⟨division⟩,⟨lessEqual⟩⟩

end Numeric
end Polylog.Fund.Packed
