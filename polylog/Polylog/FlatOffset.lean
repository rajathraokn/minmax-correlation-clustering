import Polylog.FlatWords

/-! Moving a complete subtree adds the same displacement to every address. It leaves the stored domains and queries intact. -/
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

variable {V : Type}

def shift (d : ℕ) : Clause V → Clause V
  | .base i Y => .base (i+d) Y
  | .edge i j q => .edge (i+d) (j+d) q

theorem shift_emit (T : Net V) (Y : Finset V) (i s d : ℕ) :
    (T.emit Y i s).map (shift d) = T.emit Y (i+d) (s+d) := by
  induction T generalizing Y i s with
  | empty => rfl
  | join old q Z child ih ic =>
    have h : s + d + old.size = s + old.size + d := Nat.add_right_comm ..
    have j : s + old.size + 1 + d = s + old.size + d + 1 := Nat.add_right_comm ..
    simp only [Net.emit,List.map_append,List.map_cons,shift,ih,ic,h,j]

theorem root_shift (T : Net V) (Y : Finset V) (d : ℕ) :
    (T.emit Y 0 1).map (shift d) = T.emit Y d (d+1) := by
  rw [shift_emit,Nat.zero_add,Nat.add_comm 1]

variable [LinearOrder V] (c : V → Word)

def chunk (Y : Finset V) (T : Net V) := listKey (clause c) (T.emit Y 0 1)

theorem shiftOne_eq (d : ℕ) (u : Clause V) :
    shiftOne (pairBits (d.bits,clause c u)) = clause c (shift d u) := by
  cases u <;> simp only [shiftOne,clause,shift,extractPrefix_pairBits,discardPrefix_pairBits,
    List.head?_cons,Option.getD_some,ite_true,Bool.false_eq_true,ite_false,add_eq,baseWord,edgeWord]

theorem walk_eq_shift (d : ℕ) (Y : Finset V) (T : Net V) :
    walk shiftOne d.bits (chunk c Y T) = listKey (clause c) (T.emit Y d (d+1)) := by
  rw [← root_shift,listKey,List.map_map]
  exact walk_eq (T.emit Y 0 1) (clause c) _ (fun u _ => shiftOne_eq c d u)

end Polylog.Exact.FlatNet
