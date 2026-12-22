import Polylog.SavedAnswers

/-! A single array supplies the epoch offset, the decision, the
frozen table and the joint clock. The offset is computed from all
untrimmed answers, including the last one if that answer is none. -/
namespace Polylog.Fund
open Anchor Shared Shared.LP Work Motion Finset
variable {V : Type}

structure LevelData (V : Type) where
  start : ℕ
  table : Table V
  clock : ℕ → ℚ
  error : ℚ
  live : Bool

def LevelData.output [DecidableEq V] (d : LevelData V) (F : Scene V) : Option (Table V) :=
  if d.live then some (d.table.compact F) else none

namespace Samples
open Packed
variable [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V} {B : ℚ}
    (S : Samples V) (T : Table V) (p : F.Valid G B) (L : ℕ)

attribute [local irreducible] Model.run

def allAnswers := jointAnswer (T.form p) S.Y (S.nets T F) (T.pairOrder F) S.grid

def fromAnswers (answers : ℕ → LP.Answer (Axis V)) : (T.form p).Run where
  N := S.N
  m := S.grid
  Y := S.Y
  n i q := (S.nets T F i q).size
  K i q := (S.nets T F i q).model G B (S.Y i)
  x i := (result (answers i)).1
  q i := (result (answers i)).2

theorem fromAnswers_eq : S.fromAnswers T p (S.allAnswers T p) = S.run T p := rfl

theorem shifted_answers (a : ℕ) :
    (S.afterAt a).allAnswers T p = fun i => S.allAnswers T p (a+i) := rfl

def summarize (a : ℕ) (U : (T.form p).Run) (ok : Bool) : LevelData V :=
  ⟨a,{ T with
      N := U.N, path := U.x,
      t₀ := (T.form p).shared (U.x 0), t := (T.form p).shared (U.x U.N) },
    U.stream.clock,U.stream.error,ok⟩

def specified :=
  let Z := S.trim T p L
  summarize T p (S.offset T p L) (Z.run T p) (Z.answer T p).isSome

def replayAnswers (answers : ℕ → LP.Answer (Axis V)) :=
  let U := S.fromAnswers T p answers
  let a := recent (tag U.stream.clock S.Y (Quota.threshold T.K) T.width L) S.N
  let R := (S.afterAt a).fromAnswers T p (fun i => answers (a+i))
  summarize T p a R (answers S.N).isSome

theorem replay_eq : S.replayAnswers T p L (S.allAnswers T p) = S.specified T p L := by
  unfold specified
  dsimp only
  rw [last_answer]
  rfl

def batch := collect (axes V) S.N (S.allAnswers T p)
def evaluate := S.replayAnswers T p L ((S.batch T p).get axes_all)

theorem batch_size :
    (S.batch T p).rows.size = S.N+1 ∧
    ((S.batch T p).rows.toList.map cells).sum ≤ (S.N+1)*(2*(Fintype.card V)^4) := by
  have b := (S.batch T p).cells_le
  rw [axes_length] at b
  exact ⟨(S.batch T p).size,b⟩

theorem evaluate_eq (h : S.Stopped) : S.evaluate T p L = S.specified T p L := by
  have stops : StopsAt S.N (S.allAnswers T p) := h.answers T p
  rw [evaluate,batch,get_collect stops,replay_eq]

theorem output_eq (h : S.Stopped) :
    (S.evaluate T p L).output F = (S.trim T p L).build T p := by
  rw [evaluate_eq _ _ _ _ h]
  rfl

end Samples
end Polylog.Fund
