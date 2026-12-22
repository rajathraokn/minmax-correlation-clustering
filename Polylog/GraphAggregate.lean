import Polylog.FillMesh

namespace Polylog.Exact.ScaleInput
open Shared.LP Work
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Compile
open SparseBits (after)
open BinaryArithmetic
attribute [local irreducible] WordList.mapWith

variable {V : Type} [LinearOrder V] (s : Finset V) (f : V → ℕ)

theorem product_eq :
    NaturalArray.productWords (listKey (fun i => (f i).bits) s.sort) = (∏ i ∈ s, f i).bits := by
  have h := NaturalArray.productWords_encode (s.sort.map f)
  rw [← List.prod_toFinset f (s.sort_nodup (· ≤ ·)),Finset.sort_toFinset] at h
  simpa only [NaturalArray.encode,List.map_map,Function.comp_def,listKey] using h

theorem sum_eq :
    NaturalArray.sumWords (listKey (fun i => (f i).bits) s.sort) = (∑ i ∈ s, f i).bits := by
  have h := NaturalArray.sumWords_encode (s.sort.map f)
  rw [← List.sum_toFinset f (s.sort_nodup (· ≤ ·)),Finset.sort_toFinset] at h
  simpa only [NaturalArray.encode,List.map_map,Function.comp_def,listKey] using h

theorem high_eq :
    Maximum.maxWord (listKey (fun i => (f i).bits) s.sort) = (s.sup f).bits := by
  have m : Maximum.high (s.sort.map f) = s.sup f := by
    apply eq_of_forall_ge_iff
    intro b
    simp only [Maximum.high_le,List.forall_mem_map,Finset.mem_sort,Finset.sup_le_iff]
  have h := Maximum.max_eq (s.sort.map f)
  rw [m] at h
  simpa only [NaturalArray.encode,List.map_map,Function.comp_def,listKey] using h

def prod (a b : Word) := (value a * value b).bits
theorem prod_eq (a b : ℕ) : prod a.bits b.bits = (a*b).bits := by
  rw [prod,value_bits,value_bits]

def add (a b : Word) := (value a + value b).bits
theorem add_eq (a b : ℕ) : add a.bits b.bits = (a+b).bits := by
  rw [add,value_bits,value_bits]

end Polylog.Exact.ScaleInput
