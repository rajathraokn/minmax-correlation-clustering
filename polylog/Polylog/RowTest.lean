import Polylog.RowSquare

/-! Compare the exact rational sum strictly against the movement threshold. Equality is a non-event. -/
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

open JointBits (mul mul_machine mul_eq)
open BinaryRational (leWords leWords_computes leWords_pair)

def limit (b z : Word) :=
  EpochBits.ratio (mul b (mul z z)) (BinaryRational.encode 10000)

noncomputable def limit_machine {a d : Word → Word} (b : PolyComputes a) (z : PolyComputes d) :
    PolyComputes (fun x => limit (a x) (d x)) :=
  EpochBits.ratio_machine (mul_machine b (mul_machine z z)) (const_computes _)

theorem limit_eq (b : ℕ) (z : ℚ) :
    limit (BinaryRational.encode b) (BinaryRational.encode z) =
      BinaryRational.encode ((b:ℚ)*z^2/10000) := by
  rw [limit,mul_eq,mul_eq,EpochBits.ratio_eq,sq]

def above (bound x : Word) := !(leWords (pairBits (x,bound))).head?.getD false

noncomputable def above_machine {a d : Word → Word} (bound : PolyComputes a) (x : PolyComputes d) :
    PolyComputes (fun w => [above (a w) (d w)]) := by
  let le := after (after (x.pair bound) leWords_computes) head_computes
  have h := le.cond (const_computes [false]) (const_computes [true])
  convert h using 1
  funext w
  unfold above
  cases (leWords (pairBits (d w,a w))).head?.getD false <;> rfl

theorem above_eq (a b : ℚ) :
    above (BinaryRational.encode a) (BinaryRational.encode b) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp [above,leWords_pair,not_le]

noncomputable def readTime (i data : Word) := WordList.Lookup.run (pairBits (i,data))

noncomputable def readTime_machine {a b : Word → Word} (i : PolyComputes a) (data : PolyComputes b) :
    PolyComputes (fun x => readTime (a x) (b x)) :=
  let m := after (i.pair data) WordList.Lookup.run_computes
  m

theorem readTime_eq (f : ℕ → Word) {n i : ℕ} (h : i ≤ n) :
    readTime i.bits (listKey f (List.range (n+1))) = f i := by
  have hi : i < ((List.range (n+1)).map f).length := by simp [Nat.lt_succ_of_le h]
  rw [readTime,listKey,WordList.Lookup.run_encode,List.getElem?_eq_getElem hi]
  simp only [Option.getD_some,List.getElem_map,List.getElem_range]

end Polylog.Exact.MarkBits
