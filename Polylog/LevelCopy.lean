import Polylog.LevelBuild

/-! Taking the jump sublist cannot increase its encoded length. The two additional endpoints each cost at most one copy of the input, even for a one-entry history. -/
namespace Polylog.Exact.LevelBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open JointBits (metric project project_machine project_eq)
open MarkBits (timeWord crossing columns)
open WordList.Fold

theorem sublist_length {xs ys : List Word} (h : xs.Sublist ys) :
    (WordList.encode xs).length ≤ (WordList.encode ys).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [WordList.encode,WordList.length_cons]; omega
  | cons_cons a _ ih =>
    rw [WordList.encode,WordList.encode,WordList.length_cons,WordList.length_cons]
    omega

theorem endpoints_length (x y : Word) (xs ys : List Word)
    (hx : x ∈ xs) (hy : y ∈ xs) (sub : ys.Sublist xs) :
    (WordList.encode ([x] ++ ys ++ [y])).length ≤ 3*(WordList.encode xs).length := by
  have a := sublist_length (List.singleton_sublist.mpr hx)
  have b := sublist_length (List.singleton_sublist.mpr hy)
  have h := sublist_length sub
  rw [WordList.length_encode_append,WordList.length_encode_append]
  omega

theorem ticks_length (f : ℕ → Word) (n : ℕ) (E : Finset ℕ) (ok : ∀ i ∈ E, i ≤ n) :
    (listKey (f ∘ Motion.tick E n) (List.range (E.card+2))).length ≤
    3*(listKey f (List.range (n+1))).length := by
  have sub : E.sort.Sublist (List.range (n+1)) := by
    rw [← MarkBits.sorted_hits E n ok]
    exact List.filter_sublist
  rw [listKey,← List.map_map,MarkBits.ticks,List.map_append,List.map_append,
    List.map_singleton,List.map_singleton,listKey]
  exact endpoints_length _ _ _ _
    (List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.succ_pos n),rfl⟩)
    (List.mem_map.mpr ⟨n,List.mem_range.mpr (Nat.lt_succ_self n),rfl⟩) (sub.map f)

theorem compact_length {V : Type} [LinearOrder V] [Fintype V] (t : Anchor.Table V)
    (F : Anchor.Scene V) :
    (pathWord (t.compact F)).length ≤ 3*(pathWord t).length := by
  exact ticks_length (fun i => vectorWord (axes V) (t.path i)) t.N
    (t.events F) (Motion.jump_time _ _)

end Polylog.Exact.LevelBits
