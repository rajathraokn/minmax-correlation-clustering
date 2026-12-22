import Polylog.LevelCopy

/-! The path bit bound uses the uniform optimizer height once. It does not depend on heights of earlier tables. -/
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

open Fund.Packed (arrayLimit mapped_length axes_length)

def pathLimit (n k m : ℕ) := (m+1)*(2*arrayLimit (n^4) k+2)

variable {V : Type} [LinearOrder V] [Fintype V] {k : ℕ}

theorem path_length (t : Anchor.Table V) (h : ∀ i ≤ t.N, ∀ a, NumBits k (t.path i a)) :
    (pathWord t).length ≤ pathLimit (Fintype.card V) k t.N := by
  let size := arrayLimit ((Fintype.card V)^4) k
  let rows := (List.range (t.N+1)).map (fun i => vectorWord (axes V) (t.path i))
  have b := UnitBox.fields_length (L := size) rows (by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have e := mapped_length (axes V) (t.path i) (h i (Nat.le_of_lt_succ (List.mem_range.mp hi)))
    rw [axes_length] at e
    exact e)
  have len : rows.length = t.N+1 := by simp only [rows,List.length_map,List.length_range]
  rw [Fund.Packed.fields_eq,len] at b
  exact b

open Anchor Fund
variable {F : Scene V} {G : Graph V} {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)
attribute [local irreducible] Model.run jointAnswer

theorem freeze_length (h : ∀ i, AnswerFits k (S.allAnswers t p i)) :
    (pathWord (S.freeze t p)).length ≤ pathLimit (Fintype.card V) k S.N := by
  exact path_length (S.freeze t p) (k := k) (fun i _ a => (h i a).1)

theorem published_length (h : ∀ i, AnswerFits k (S.allAnswers t p i)) :
    (pathWord ((S.freeze t p).compact F)).length ≤ 3*pathLimit (Fintype.card V) k S.N :=
  (compact_length _ _).trans (Nat.mul_le_mul_left 3 (freeze_length S t p h))

end Polylog.Exact.LevelBits
