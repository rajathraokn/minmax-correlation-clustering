import Polylog.FlatHead

/-! Storage depends on the number of vertices and joins. Clause addresses are bounded before counting their bits, so repeated shifts incur no exponential overhead. -/
namespace Polylog.Exact.FlatNet
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Net Query Clause)
open ScaleInput (add add_eq)
open BinaryArithmetic
open WordList.Fold

open ScaleInput (bagBound set_size node node_length)

def limit (n : ℕ) := 10*n + 4*bagBound n n + 12

def storage (n : ℕ) := bagBound (2*n+1) (limit n)

variable {V : Type} [LinearOrder V] [Fintype V] {n : ℕ}

theorem domain_size (v : Fintype.card V ≤ n) (s : Finset V) :
    (setKey node s).length ≤ bagBound n n :=
  set_size s node ((Finset.card_le_univ s).trans v) (fun u _ => (node_length u).trans v)

theorem address_size {i : ℕ} (h : i < n+1) : i.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact (Nat.le_of_lt_succ h).trans_lt Nat.lt_two_pow_self

theorem clause_size (v : Fintype.card V ≤ n) (t : Clause V) (small : t.inside (n+1)) :
    (clause node t).length ≤ limit n := by
  cases t with
  | base i Y =>
    have a := address_size (i := i) (n := n) small
    have d := domain_size v Y
    simp only [clause,pairBits_length,List.length_cons,List.length_nil,limit]
    omega
  | edge i j q =>
    have a := address_size small.1
    have b := address_size small.2
    have d := domain_size v q.A
    have e := domain_size v q.D
    simp only [clause,pairBits_length,List.length_cons,List.length_nil,limit]
    omega

theorem chunk_size (v : Fintype.card V ≤ n) (Y : Finset V) (T : Net V) (ht : T.size ≤ n) :
    (chunk node Y T).length ≤ storage n := by
  have bound : ∀ t ∈ T.emit Y 0 1, (clause node t).length ≤ limit n := by
    intro t h
    apply clause_size v t
    have r := Net.bounded (T := T) (Y := Y) (i := 0) (start := 1) (by decide) t h
    cases t <;> simp only [Clause.inside] at r ⊢ <;> omega
  have h := UnitBox.fields_length (L := limit n) ((T.emit Y 0 1).map (clause node)) (by
    intro w m
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp m
    exact bound t mem)
  rw [Fund.Packed.fields_eq,List.length_map,Net.length] at h
  exact h.trans (Nat.mul_le_mul_right _ (show 2*T.size+1 ≤ 2*n+1 by omega))

end Polylog.Exact.FlatNet
