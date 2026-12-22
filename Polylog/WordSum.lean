import Polylog.WordLookup
import Polylog.TapeList

/-! The previous PLumen construction computes a normalized sum by a
bounded fold. Here we pay for each word separately. This makes the
space allowance linear in the encoded input length. -/
namespace Polylog.Fund.Packed.Numeric
open Exact Turing OAI.MetricKMedianRecovery
open Exact.UnitBox (Word)
open OAI.MetricKMedianRecovery.BitMachine

def scalars (xs : List ℚ) := WordList.encode (xs.map rational)

theorem scalars_eq (v : Array ℚ) : arrayWord v = scalars v.toList :=
  fields_eq _

theorem input_bits (x : ℚ) : NumBits (rational x).length x := by
  have b (n : ℕ) : n ≤ 2^n.bits.length := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.lt_size_self n).le
  have le : x.num.natAbs.bits.length + x.den.bits.length ≤ (rational x).length := by
    rw [rational,UnitBox.pair_length,List.length_cons]
    omega
  exact ⟨(b _).trans (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right ..).trans le)),
    (b _).trans (Nat.pow_le_pow_right (by decide) ((Nat.le_add_left ..).trans le))⟩

theorem sum_bits (xs : List ℚ) : NumBits (scalars xs).length xs.sum := by
  induction xs with
  | nil => exact RationalHeight.zero 0
  | cons x xs ih =>
    rw [List.sum_cons]
    apply ((input_bits x).add ih).mono
    unfold scalars
    rw [List.map_cons,WordList.encode,WordList.length_cons]
    omega

theorem prefix_bound (xs : List ℚ) (n : ℕ) :
    (rational (xs.take n).sum).length ≤ 3*(scalars xs).length+6 := by
  have le : (scalars (xs.take n)).length ≤ (scalars xs).length := by
    rw [scalars,List.map_take,scalars]
    exact WordList.length_encode_take _ _
  exact rational_length ((sum_bits _).mono le)

def addOp : Word → Word := BinaryRational.addWords ∘ discardPrefix
noncomputable def addOp_machine : PolyComputes addOp :=
  discardPrefix_computes.comp BinaryRational.addWords_computes

theorem fold_add (xs : List ℚ) (a : ℚ) (ctx : Word) :
    (xs.map rational).foldl (WordList.Fold.operation addOp ctx) (rational a) =
      rational (a+xs.sum) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have op : WordList.Fold.operation addOp ctx (rational a) (rational x) = rational (a+x) := by
      simp only [WordList.Fold.operation,addOp,Function.comp_apply,discardPrefix_pairBits,
        rational_eq,BinaryRational.addWords_pair,add_comm x a]
    rw [List.map_cons,List.foldl_cons,op,ih,List.sum_cons,add_assoc]

noncomputable def sumWords (x : Word) : Word :=
  WordList.Fold.run addOp (6*Polynomial.X+8) (WordList.Fold.pack x [] (rational 0))

noncomputable def sum_machine : PolyComputes sumWords :=
  (WordList.Fold.pack_computes id_computes (const_computes []) (const_computes (rational 0))).comp
    (WordList.Fold.run_computes addOp_machine (6*Polynomial.X+8))

theorem sum_correct (xs : List ℚ) : sumWords (scalars xs) = rational xs.sum := by
  unfold sumWords scalars
  rw [WordList.Fold.run_encode _ _ _ _ _ (3*(scalars xs).length+6)]
  · simpa only [zero_add] using fold_add xs 0 []
  · intro n
    rw [← List.map_take,fold_add,zero_add]
    exact prefix_bound xs n
  · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
      WordList.Fold.length_pack,List.length_nil,scalars]
    omega

noncomputable def arraySum :
    TM2ComputableInPolyTime arrayWord rational (fun v => v.toList.sum) :=
  sum_machine.reencode _ _ (fun v => by rw [scalars_eq,sum_correct])

end Polylog.Fund.Packed.Numeric
