import Polylog.BitScale

/-! Composition rules for functions returning binary naturals.
Exponents and factorial arguments are lengths of polynomial-time
outputs. No iteration count is taken directly from a binary integer. -/
namespace Polylog.Exact.BitNat
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open BinaryArithmetic
open UnitBox (Word)

abbrev Computes (f : Word → ℕ) := PolyComputes (fun x => (f x).bits)

variable {f g : Word → ℕ} {u : Word → Word}

noncomputable def plus (hf : Computes f) (hg : Computes g) :
    Computes (fun x => f x + g x) := by
  simpa only [value_bits] using NatOps.add hf hg

noncomputable def times (hf : Computes f) (hg : Computes g) :
    Computes (fun x => f x * g x) := by
  simpa only [value_bits] using NatOps.mul hf hg

noncomputable def square (hf : Computes f) : Computes (fun x => f x ^ 2) := by
  simpa only [sq] using times hf hf

noncomputable def literal (k : ℕ) : Computes (fun _ => k) :=
  const_computes k.bits

noncomputable def length (hu : PolyComputes u) : Computes (fun x => (u x).length) := by
  simpa only [Function.comp_def,UnaryResources.lengthBits_eq] using
    hu.comp UnaryResources.lengthBits_computes

noncomputable def power (hf : Computes f) (hu : PolyComputes u) :
    Computes (fun x => f x ^ (u x).length) := by
  simpa only [Function.comp_def,NaturalArray.exponentiate_pair] using
    (hu.pair hf).comp NaturalArray.exponentiate_computes

theorem factorial_eq (x : Word) :
    NaturalArray.factorialWords x = x.length.factorial.bits := by
  rw [← NaturalArray.factorialWords_replicate]
  simp only [NaturalArray.factorialWords,BinaryEllipsoidInitial.indices,
    BinaryEllipsoidInitial.dummy,Function.comp_apply,WordList.repeatWords_pair,
    List.length_replicate]

noncomputable def fact (hu : PolyComputes u) :
    Computes (fun x => (u x).length.factorial) := by
  simpa only [Function.comp_def,factorial_eq] using
    hu.comp NaturalArray.factorialWords_computes

end Polylog.Exact.BitNat
