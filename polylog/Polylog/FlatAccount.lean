import Polylog.FlatStep

/-! Every retained child pays for its new connecting edge from its own base clause. The size estimate covers every intermediate suffix, including repeated identifiers. -/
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

variable {V I : Type} [LinearOrder V] (c : V → Word) (d : I → Word)
    (q : I → Query V) (Z : Finset V) (T : I → Net V)

theorem joins_le (Y : Finset V) (P : Net V) :
    P.size+1 ≤ (chunk c Y P).length := by
  have h := WordList.length_le_encode ((P.emit Y 0 1).map (clause c))
  rw [List.length_map,Net.length] at h
  exact le_trans (by omega) h

theorem payload_size (i : I) : (T i).size+1 ≤ (payload c d q Z T i).length := by
  rw [payload,length_pack]
  have h := joins_le c Z (T i)
  omega

theorem splice_size (P : Net V) (l : List I) :
    (Net.splice q Z T P l).size ≤ P.size + (listKey (payload c d q Z T) l).length := by
  induction l with
  | nil => simp [Net.splice]
  | cons i l ih =>
    have h := payload_size c d q Z T i
    unfold listKey at ih
    rw [Net.splice,Net.size,listKey,List.map_cons,WordList.encode,WordList.length_cons]
    omega

theorem dropped_size (P : Net V) (l : List I) (j : ℕ) :
    (Net.splice q Z T P (l.drop j)).size ≤ P.size + (listKey (payload c d q Z T) l).length := by
  refine (splice_size c d q Z T P _).trans (Nat.add_le_add_left ?_ _)
  rw [listKey,List.map_drop]
  exact WordList.length_encode_drop _ _

end Polylog.Exact.FlatNet
