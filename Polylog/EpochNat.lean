import Polylog.JointShared

/-! Convert the signed integer floor to a natural by dropping its sign or returning zero. The same proof works when the rational is negative. -/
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

def positivePart (x : Word) :=
  if x.head?.getD false then [] else x.tail

noncomputable def positivePart_machine : PolyComputes positivePart :=
  head_computes.cond (const_computes []) WordOperations.tail_computes

theorem positivePart_eq (z : ℤ) :
    positivePart (Signed.encode z) = z.toNat.bits := by
  cases z with
  | ofNat n => simp [positivePart,Signed.encode]
  | negSucc n => simp [positivePart,Signed.encode,Nat.zero_bits]

def roundDown (x : Word) := positivePart (floorWords x)

noncomputable def roundDown_machine : PolyComputes roundDown :=
  floorWords_computes.comp positivePart_machine

theorem roundDown_eq (q : ℚ) :
    roundDown (BinaryRational.encode q) = (⌊q⌋₊).bits := by
  rw [roundDown,floorWords_encode,positivePart_eq,Int.floor_toNat]

def ratio (x y : Word) := divide (pairBits (x,y))

noncomputable def ratio_machine {a b : Word → Word} (x : PolyComputes a) (y : PolyComputes b) :
    PolyComputes (fun w => ratio (a w) (b w)) :=
  let m := after (x.pair y) divWords_computes
  m

theorem ratio_eq (a b : ℚ) :
    ratio (BinaryRational.encode a) (BinaryRational.encode b) = BinaryRational.encode (a/b) :=
  divWords_pair ..

end Polylog.Exact.EpochBits
