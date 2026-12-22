import Polylog.TapeBits
import Polylog.BoxWord

/-! Extend the existing binary LP encoding to rational arrays.
A sign bit precedes the numerator's magnitude, including at zero.
The denominator is encoded in binary. -/
namespace Polylog.Fund.Packed
open Exact Exact.UnitBox Shared.LP
variable {I : Type} {k : ℕ}

def rational (x : ℚ) : Word :=
  pair (decide (x.num < 0) :: x.num.natAbs.bits) x.den.bits

theorem rational_length {x : ℚ} (ht : NumBits k x) :
    (rational x).length ≤ 3*k+6 := by
  have b (n : ℕ) (h : n ≤ 2^k) : n.bits.length ≤ k+1 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (h.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)))
  have a := b _ ht.1
  have d := b _ ht.2
  rw [rational,pair_length,List.length_cons]
  omega

def arrayWord (v : Array ℚ) := fields (v.toList.map rational)
def arrayLimit (d k : ℕ) := d*(2*(3*k+6)+2)

theorem mapped_length (xs : List I) (f : I → ℚ) (ht : ∀ i, NumBits k (f i)) :
    (arrayWord (xs.map f).toArray).length ≤ arrayLimit xs.length k := by
  rw [arrayWord,List.toList_toArray,List.map_map]
  have ok := fields_length (L := 3*k+6) (xs.map (rational ∘ f)) (by
    intro w m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact rational_length (ht i))
  rw [List.length_map] at ok
  exact ok

def answerWord {order : List I} (a : Saved order) : Word :=
  match a with
  | none => [false]
  | some (p,q) => true :: pair (arrayWord p.data) (arrayWord q.data)

def answerLimit (d k : ℕ) := 3*arrayLimit d k+2

theorem answer_length (order : List I) {a : Answer I} (h : AnswerFits k a) :
    (answerWord (store order a)).length ≤ answerLimit order.length k := by
  cases a with
  | none => change 1 ≤ 3*arrayLimit order.length k+2; omega
  | some p =>
    have x := mapped_length order p.1 (k := k) (fun i => (h i).1)
    have y := mapped_length order p.2 (k := k) (fun i => (h i).2)
    simp only [store,Option.map_some,answerWord,vector,List.length_cons,pair_length,answerLimit]
    omega

def batchWord {order : List I} {n : ℕ} (a : Batch order n) :=
  fields (a.rows.toList.map answerWord)

theorem batch_length (order : List I) (n : ℕ) {f : ℕ → Answer I}
    (h : ∀ i, AnswerFits k (f i)) :
    (batchWord (collect order n f)).length ≤ (n+1)*(2*answerLimit order.length k+2) := by
  simp only [batchWord,collect,Array.toList_ofFn]
  have sz := fields_length (L := answerLimit order.length k)
    ((List.ofFn fun i : Fin (n+1) => store order (f i)).map answerWord) (by
      intro w m
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mv
      exact answer_length order (h _))
  rw [List.length_map,List.length_ofFn] at sz
  exact sz

end Polylog.Fund.Packed
