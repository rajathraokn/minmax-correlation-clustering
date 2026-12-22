import Polylog.EpochNat

/-! Compute the epoch integer using rational arithmetic followed by one floor. No clock or tick is expanded in unary. -/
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

def delta (b z l : Word) :=
  ratio (mul (mul b b) (mul z z)) (scale (10^10) (mul l l))

noncomputable def delta_machine {f g h : Word → Word}
    (b : PolyComputes f) (z : PolyComputes g) (l : PolyComputes h) :
    PolyComputes (fun x => delta (f x) (g x) (h x)) :=
  ratio_machine (mul_machine (mul_machine b b) (mul_machine z z))
    (scale_machine (10^10) (mul_machine l l))

theorem delta_eq (b z l : ℚ) :
    delta (BinaryRational.encode b) (BinaryRational.encode z) (BinaryRational.encode l) =
      BinaryRational.encode (Motion.allowance b z l) := by
  simp only [delta,mul_eq,scale_eq,ratio_eq,Motion.allowance,sq]

def mark (d b price count : Word) :=
  roundDown (addWords (pairBits (ratio price d,ratio (scale 100 count) b)))

noncomputable def mark_machine {f g h k : Word → Word}
    (d : PolyComputes f) (b : PolyComputes g) (price : PolyComputes h) (cnt : PolyComputes k) :
    PolyComputes (fun x => mark (f x) (g x) (h x) (k x)) :=
  let t := (ratio_machine price d).pair (ratio_machine (scale_machine 100 cnt) b)
  let m := after (after t addWords_computes) roundDown_machine
  m

theorem mark_eq (d b price : ℚ) (k : ℕ) :
    mark (BinaryRational.encode d) (BinaryRational.encode b)
      (BinaryRational.encode price) (BinaryRational.encode k) =
      (Motion.stamp d b price k).bits := by
  rw [mark,scale_eq,ratio_eq,ratio_eq,addWords_pair,roundDown_eq]
  rfl

end Polylog.Exact.EpochBits
