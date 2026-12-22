import Polylog.BoxIndex
import Mathlib.Data.Nat.Size

/-! Adapted for this project from the unit-box input of the previous
release (machine/PBase, PArith, PWord, PPrism), including the encoding
conventions of OpenAI's KMedianRecovery at 231fff3 (Apache 2.0).
See REFERENCE.md and LICENSE-Box. This file specializes the rational
fields to integer input and proves a bound for the actual bit list. -/
namespace Polylog.Exact.UnitBox

abbrev Word := List Bool

def pair (x y : Word) : Word := x.flatMap (fun b => [true,b]) ++ [false] ++ y

def fields : List Word → Word
  | [] => []
  | v::vs => true :: pair v (fields vs)

def scalar (z : ℤ) := pair (decide (z < 0) :: z.natAbs.bits) (Nat.bits 1)

def row {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :=
  pair (fields (List.ofFn fun j => scalar (a j))) (scalar b)

def encode (q : Question) :=
  pair (List.replicate q.cols true) (pair (List.replicate q.rows true)
    (pair (Nat.bits 1) (fields (List.ofFn fun i => row (q.coeff i) (q.rhs i)))))

theorem pair_length (x y : Word) : (pair x y).length = 2*x.length+1+y.length := by
  induction x with
  | nil => simp [pair,add_comm]
  | cons a x ih =>
    change (true :: a :: pair x y).length = _
    rw [List.length_cons,List.length_cons,ih,List.length_cons]
    omega

theorem fields_length {L : ℕ} (xs : List Word) (ht : ∀ v ∈ xs, v.length ≤ L) :
    (fields xs).length ≤ xs.length*(2*L+2) := by
  induction xs with
  | nil => simp [fields]
  | cons v xs ih =>
    have h := ih (fun w hw => ht w (List.mem_cons_of_mem _ hw))
    have l := ht v (List.mem_cons_self ..)
    rw [fields,List.length_cons,pair_length,List.length_cons,Nat.succ_mul xs.length]
    omega

theorem fields_ofFn {n L : ℕ} (f : Fin n → Word) (ht : ∀ i, (f i).length ≤ L) :
    (fields (List.ofFn f)).length ≤ n*(2*L+2) := by
  have b := fields_length (L := L) (List.ofFn f) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact ht i)
  rwa [List.length_ofFn] at b

theorem scalar_length {z : ℤ} {L : ℕ} (ht : z.natAbs ≤ 2^L) :
    (scalar z).length ≤ 3*L+6 := by
  have s : z.natAbs.size ≤ L+1 :=
    Nat.size_le.mpr (ht.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)))
  rw [scalar,pair_length,List.length_cons,Nat.size_eq_bits_len,show (Nat.bits 1).length = 1 by decide]
  omega

theorem row_length {n L : ℕ} {a : Fin n → ℤ} {b : ℤ}
    (ha : ∀ j, (a j).natAbs ≤ 2^L) (hb : b.natAbs ≤ 2^L) :
    (row a b).length ≤ 2*(n*(2*(3*L+6)+2))+1+(3*L+6) := by
  rw [row,pair_length]
  have h := fields_ofFn (fun j => scalar (a j)) (fun j => scalar_length (ha j))
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) _) (scalar_length hb)

theorem encode_length {q : Question} {L : ℕ} (ht : Small q L) :
    (encode q).length ≤ sizeCap q.rows q.cols L := by
  have b := fields_ofFn (fun i => row (q.coeff i) (q.rhs i))
    (fun i => row_length (ht.1 i) (ht.2 i))
  simp only [encode,pair_length,List.length_replicate,show (Nat.bits 1).length = 1 by decide,sizeCap]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left b _) _) _

end Polylog.Exact.UnitBox
