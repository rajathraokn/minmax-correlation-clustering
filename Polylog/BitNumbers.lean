import Polylog.WordClock

/- Modified from OpenAI's Lean math library at
231fff3d84657fd4e36282e32c099d048bbe6b68 (KMedianRecovery), under
Apache 2.0. See LICENSE-Box and REFERENCE.md. Modules regrouped and
imports narrowed for Lean 4.37. Selection based on the previous
Astra upper bound with the local arithmetic and matrix encodings. -/

namespace OAI.MetricKMedianRecovery.BitMachine
open WordOperations BinaryArithmetic

-- Source Encoding/Encode2.lean
namespace BinaryRational
lemma encode_length (q : ℚ) : (encode q).length=2*(q.num.natAbs.size+1)+1+q.den.size := by
  simp only [encode,pairBits_length,Signed.encode_length,←Nat.size_eq_bits_len]
lemma encode_height {q : ℚ} {b : ℕ} (hq : RationalHeight.Height q b) :
    (encode q).length≤3*b+6 := by
  have hn := Nat.size_le_size hq.1
  have hd := Nat.size_le_size hq.2
  rw [Nat.size_pow] at hn hd
  rw [encode_length]
  omega
lemma input_height (q : ℚ) : RationalHeight.Height q (encode q).length := by
  rw [encode_length]
  constructor
  · apply Nat.le_of_lt
    apply Nat.size_le.mp
    omega
  · apply Nat.le_of_lt
    apply Nat.size_le.mp
    omega
end BinaryRational

namespace BinaryRational

-- Source Encoding/DivNatWords.lean
def castIntWords (x : List Bool) : List Bool := pairBits (x,Nat.bits 1)
noncomputable def castIntWords_computes : PolyComputes castIntWords := id_computes.pair (const_computes (Nat.bits 1))
lemma castIntWords_encode (z : ℤ) : castIntWords (Signed.encode z)=encode (z:ℚ) := by
  simp only [castIntWords,encode,Rat.num_intCast,Rat.den_intCast]

-- The two machines are the ones already used for the stored rationals.
open Polylog.Fund.Packed
noncomputable def subWords_computes : PolyComputes Numeric.sub := Numeric.sub_machine
noncomputable def divWords_computes : PolyComputes Numeric.divide := Numeric.divide_machine
lemma subWords_pair (x y : ℚ) : Numeric.sub (pairBits (encode x,encode y)) = encode (x-y) :=
  Numeric.sub_correct (x,y)
lemma divWords_pair (x y : ℚ) : Numeric.divide (pairBits (encode x,encode y)) = encode (x/y) :=
  Numeric.divide_correct (x,y)

-- Source Recovery/NumAbs.lean
def natWords (x : List Bool) : List Bool := castIntWords (Signed.encode (value x:ℤ))
noncomputable def natWords_computes : PolyComputes natWords :=
  (Signed.cast_computes id_computes).comp castIntWords_computes
lemma natWords_bits (n : ℕ) : natWords n.bits=encode (n:ℚ) := by
  simp only [natWords,value_bits,castIntWords_encode,Int.cast_natCast]
end BinaryRational

-- Source Encoding/Words.lean
namespace RatOps
open BinaryRational
noncomputable def ofWords {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x=>encode (decode (f x))) := by
  have hh := hf.comp BinaryRational.normalize_computes
  simpa only [Function.comp_def] using hh
noncomputable def nat {f : List Bool → List Bool} (hf : PolyComputes f) :
    PolyComputes (fun x=>encode (value (f x):ℚ)) := by
  have hh := hf.comp BinaryRational.natWords_computes
  simpa only [Function.comp_def,BinaryRational.natWords,BinaryRational.castIntWords_encode,Int.cast_natCast] using hh
noncomputable def const (r : ℚ) : PolyComputes (fun _ : List Bool=>encode r) := const_computes (encode r)
noncomputable def add {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>encode (f x))) (hg : PolyComputes (fun x=>encode (g x))) :
    PolyComputes (fun x=>encode (f x+g x)) := by
  have hh := (hf.pair hg).comp addWords_computes
  simpa only [Function.comp_def,addWords_pair] using hh
noncomputable def mul {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>encode (f x))) (hg : PolyComputes (fun x=>encode (g x))) :
    PolyComputes (fun x=>encode (f x*g x)) := by
  have hh := (hf.pair hg).comp mulWords_computes
  simpa only [Function.comp_def,mulWords_pair] using hh
noncomputable def sub {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>encode (f x))) (hg : PolyComputes (fun x=>encode (g x))) :
    PolyComputes (fun x=>encode (f x-g x)) := by
  have hh := (hf.pair hg).comp subWords_computes
  simpa only [Function.comp_def,subWords_pair] using hh
noncomputable def div {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>encode (f x))) (hg : PolyComputes (fun x=>encode (g x))) :
    PolyComputes (fun x=>encode (f x/g x)) := by
  have hh := (hf.pair hg).comp divWords_computes
  simpa only [Function.comp_def,divWords_pair] using hh

end RatOps

-- Source Recovery/Basic.lean
namespace RatOps
noncomputable def le {f g : List Bool → ℚ}
    (hf : PolyComputes (fun x=>BinaryRational.encode (f x)))
    (hg : PolyComputes (fun x=>BinaryRational.encode (g x))) :
    PolyComputes (fun x=>[decide (f x≤g x)]) := by
  have hh := (hf.pair hg).comp BinaryRational.leWords_computes
  simpa only [Function.comp_def,BinaryRational.leWords_pair] using hh
end RatOps

end OAI.MetricKMedianRecovery.BitMachine
