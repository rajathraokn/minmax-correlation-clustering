import Polylog.TrackSlice

/-! Rounding up twice is a single four-bit right shift after adding fifteen. The zero capacity still gives threshold one. -/
namespace Polylog.Exact.TrackBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open Fund.Packed.Numeric (clockWords clock_machine clock_value)
open WordList.Fold

open BinaryArithmetic (value value_bits)

def scaled (w : Word) := (ScaleInput.add w (Nat.bits 15)).tail.tail.tail.tail

noncomputable def scaled_machine : PolyComputes scaled :=
  let n := NatOps.add id_computes (const_computes (Nat.bits 15))
  let t := WordOperations.tail_computes
  let proof := after (after (after (after n t) t) t) t
  proof

theorem scaled_eq (k : ℕ) : scaled k.bits = ((k+15)/16).bits := by
  rw [scaled,ScaleInput.add_eq]
  simp only [← Nat.div2_bits_eq_tail,Nat.div2_val]
  congr 1
  omega

def threshold (w : Word) :=
  if decide (value (scaled w) = 0) then Nat.bits 1 else scaled w

noncomputable def threshold_machine : PolyComputes threshold :=
  (NatOps.zero scaled_machine).cond (const_computes _) scaled_machine

theorem threshold_eq (k : ℕ) : threshold k.bits = (Quota.threshold k).bits := by
  rw [threshold,scaled_eq,value_bits,Quota.threshold,Quota.density]
  simp only [decide_eq_true_eq]
  split <;> congr 1 <;> omega

def rawParams (k : ℕ) (z : ℚ) (L : ℕ) := pack k.bits (BinaryRational.encode z) L.bits

def makeParams (w : Word) :=
  pack (BinaryRational.natWords (threshold (items w))) (context w)
    (BinaryRational.natWords (accum w))

noncomputable def makeParams_machine : PolyComputes makeParams :=
  let cast := BinaryRational.natWords_computes
  pack_computes (after (after items_computes threshold_machine) cast)
    context_computes (after accum_computes cast)

theorem makeParams_eq (k : ℕ) (z : ℚ) (L : ℕ) :
    makeParams (rawParams k z L) = settings (Quota.threshold k) z L := by
  simp only [makeParams,rawParams,items_pack,context_pack,accum_pack,threshold_eq,
    BinaryRational.natWords_bits,settings]

end Polylog.Exact.TrackBits
