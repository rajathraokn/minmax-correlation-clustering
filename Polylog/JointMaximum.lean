import Polylog.JointSeriesSpec

/-! Start with zero even for an empty family. Each step selects one of its two inputs, so the short-fold machine needs no extra bit-growth estimate. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open BinaryRational (leWords leWords_pair leWords_computes)

def larger (x : Word) :=
  let a := accum x
  let w := context x
  if decide (a = []) then w
  else if (leWords (pairBits (a,w))).head?.getD false then w else a

noncomputable def larger_machine : PolyComputes larger :=
  let a := accum_computes
  let w := context_computes
  let le := after (after (a.pair w) leWords_computes) head_computes
  (after a isEmpty_computes).cond w (le.cond w a)

theorem short_larger : ShortFold.Short larger := by
  intro a w
  change (larger (pack [] w a)).length ≤ _
  simp only [larger,context_pack,accum_pack]
  split_ifs <;> omega

theorem larger_eq (a b : ℚ) :
    operation larger [] (BinaryRational.encode a) (BinaryRational.encode b) =
      BinaryRational.encode (max a b) := by
  have ne : BinaryRational.encode a ≠ [] := by
    intro h
    have e := congrArg List.length h
    rw [BinaryRational.encode,pairBits_length,List.length_nil] at e
    omega
  change larger (pack [] (BinaryRational.encode b) (BinaryRational.encode a)) = _
  simp only [larger,context_pack,accum_pack,leWords_pair]
  by_cases h : a ≤ b
  · simp [ne,h]
  · simp [ne,h,max_eq_left (le_of_not_ge h)]

theorem folded_max (l : List ℚ) (a : ℚ) :
    (l.map BinaryRational.encode).foldl (operation larger []) (BinaryRational.encode a) =
      BinaryRational.encode (l.foldl max a) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [List.map_cons,List.foldl_cons,larger_eq,ih,List.foldl_cons]

noncomputable def peak (w : Word) :=
  ShortFold.run larger (WordList.cons (BinaryRational.encode 0) w)

noncomputable def peak_machine : PolyComputes peak :=
  let m := after (WordList.cons_computes (const_computes (BinaryRational.encode 0)) id_computes)
    (ShortFold.machine larger_machine)
  m

theorem peak_eq (l : List ℚ) :
    peak (RationalArray.encode l) = BinaryRational.encode (l.foldl max 0) := by
  change ShortFold.run larger (WordList.encode (BinaryRational.encode 0 :: l.map BinaryRational.encode)) = _
  rw [ShortFold.eq short_larger,List.foldl_cons]
  have firstZero : operation larger [] [] (BinaryRational.encode 0) = BinaryRational.encode 0 := by
    change larger (pack [] (BinaryRational.encode 0) []) = _
    simp only [larger,context_pack,accum_pack]
    rfl
  rw [firstZero,folded_max]

end Polylog.Exact.JointBits
