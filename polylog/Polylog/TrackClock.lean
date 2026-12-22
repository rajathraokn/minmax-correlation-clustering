import Polylog.SelectSlack

/-! The anchor enumeration already removes repeats. This avoids deduplicating the much larger Cartesian product or assuming inactive slacks vanish. -/
namespace Polylog.Exact.TrackBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open Fund.Packed.Numeric (clockWords clock_machine clock_value)
open WordList.Fold

open Shared (Form Net)

noncomputable def score (all keys ans : Word) :=
  if ans.head?.getD false then
    clockWords (restrictVector all (discardPrefix ans.tail) keys)
  else BinaryRational.encode 0

noncomputable def score_machine {a b d : Word → Word}
    (all : PolyComputes a) (keys : PolyComputes b) (ans : PolyComputes d) :
    PolyComputes (fun x => score (a x) (b x) (d x)) :=
  let data := second (after ans WordOperations.tail_computes)
  let sum := after (restrictVector_machine all data keys) clock_machine
  (after ans head_computes).cond sum (const_computes _)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (hc : Function.Injective c)
    (z : Shared.LP.Answer (Axis V))
include hc

theorem score_eq (l : List (Axis V)) (unique : l.Nodup) :
    score (setKey c Finset.univ) (listKey (duo c (duo (duo c c) c)) l)
        (answerWord (store (axes V) z)) =
      BinaryRational.encode (Grid.value l.toFinset (Shared.LP.result z).2) := by
  cases z with
  | none =>
    change BinaryRational.encode 0 =
      BinaryRational.encode (Grid.value l.toFinset (fun _ => 0))
    simp [Grid.value]
  | some p =>
    change score _ _ (true :: pairBits (arrayWord (Fund.Packed.vector (axes V) p.1).data,
      arrayWord (Fund.Packed.vector (axes V) p.2).data)) =
      BinaryRational.encode (Grid.value l.toFinset p.2)
    simp only [score,List.head?_cons,Option.getD_some,ite_true,List.tail_cons,discardPrefix_pairBits]
    exact restrictClock_eq c hc p.2 l unique

theorem activeScore_eq (A : Form V (V × V)) (Y : Finset V) (order : List ↥A.I)
    (T : ↥A.I → Net V) (all : ∀ i, i ∈ order) (unique : order.Nodup) :
    score (setKey c Finset.univ)
      (cross (setKey c Y) (cross (listKey (duo c c) (order.map Subtype.val)) (setKey c Y)))
      (answerWord (store (axes V) z)) =
      BinaryRational.encode (Grid.value (Y ×ˢ (A.I ×ˢ Y)) (Shared.LP.result z).2) := by
  have nodup : (manyModel A Y order T).order.Nodup :=
    List.Nodup.product (Finset.sort_nodup ..)
      (List.Nodup.product (unique.map Subtype.val_injective) (Finset.sort_nodup ..))
  unfold setKey
  rw [cross_eq,cross_eq,← many_active A Y order T all]
  exact score_eq c hc z _ nodup

end Polylog.Exact.TrackBits
