import Polylog.Series

namespace Polylog.Exact.Builds
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
variable {X : Type*} {s : X → Word} {k l : X → ℕ} {a b : X → ℚ}

theorem plus (h : Builds s (fun x => (k x).bits)) (j : Builds s (fun x => (l x).bits)) :
    Builds s (fun x => (k x+l x).bits) := by
  obtain ⟨_,⟨hf⟩,ef⟩ := h
  obtain ⟨_,⟨hg⟩,eg⟩ := j
  exact Builds.apply (NatOps.add hf hg) (fun x => by rw [ef,eg,BinaryArithmetic.value_bits,
    BinaryArithmetic.value_bits])

theorem times (h : Builds s (fun x => (k x).bits)) (j : Builds s (fun x => (l x).bits)) :
    Builds s (fun x => (k x*l x).bits) := by
  obtain ⟨_,⟨hf⟩,ef⟩ := h
  obtain ⟨_,⟨hg⟩,eg⟩ := j
  exact Builds.apply (NatOps.mul hf hg) (fun x => by rw [ef,eg,BinaryArithmetic.value_bits,
    BinaryArithmetic.value_bits])

theorem ofNat (h : Builds s (fun x => (k x).bits)) :
    Builds s (fun x => BinaryRational.encode (k x:ℚ)) :=
  h.next BinaryRational.natWords_computes (fun _ => BinaryRational.natWords_bits _)

theorem product (h : Builds s (fun x => BinaryRational.encode (a x)))
    (j : Builds s (fun x => BinaryRational.encode (b x))) :
    Builds s (fun x => BinaryRational.encode (a x*b x)) :=
  (h.pair j).next BinaryRational.mulWords_computes (fun _ => BinaryRational.mulWords_pair ..)

theorem negative (h : Builds s (fun x => BinaryRational.encode (a x))) :
    Builds s (fun x => BinaryRational.encode (-a x)) :=
  h.next BinaryRational.negWords_computes (fun _ => BinaryRational.negWords_encode _)

theorem den (h : Builds s (fun x => BinaryRational.encode (a x))) :
    Builds s (fun x => (a x).den.bits) :=
  h.next BinaryRational.denominator_computes (fun _ => BinaryRational.denominator_encode _)

theorem absNum (h : Builds s (fun x => BinaryRational.encode (a x))) :
    Builds s (fun x => (a x).num.natAbs.bits) :=
  h.next BinaryBoundedDecision.numAbs_computes (fun _ => BinaryBoundedDecision.numAbs_encode _)

theorem wordSize {a : X → Word} (h : Builds s a) :
    Builds s (fun x => (a x).length.bits) :=
  h.next UnaryResources.lengthBits_computes (fun _ => UnaryResources.lengthBits_eq _)

theorem left (a b : X → Word) : Builds (fun x => pairBits (a x,b x)) a :=
  Builds.apply extractPrefix_computes (fun _ => extractPrefix_pairBits ..)

theorem right (a b : X → Word) : Builds (fun x => pairBits (a x,b x)) b :=
  Builds.apply discardPrefix_computes (fun _ => discardPrefix_pairBits ..)

end Polylog.Exact.Builds
