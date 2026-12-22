import Polylog.LevelReachedSize

/-! Encode the whole route and its three query coordinates. Use a separate tag for a non-root supplier, including the empty route at level zero. -/
namespace Polylog.Exact.EventBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open FlatNet (chunk fresh resize)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

def triple := duo Nat.bits (duo Nat.bits Nat.bits)
def digit (d : Digit) := duo Nat.bits triple (d.level,d.key)
def route (a : Route) := listKey digit a

def owner : Owner → Word
  | none => []
  | some k => true :: duo route triple k

theorem triple_injective : Function.Injective triple :=
  duo_injection bits_injection (duo_injection bits_injection bits_injection)

theorem digit_injective : Function.Injective digit := by
  intro d e h
  have eq := duo_injection bits_injection triple_injective h
  exact Digit.unique (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem list_injective {A : Type} {k : A → Word} (h : Function.Injective k) :
    Function.Injective (listKey k) := by
  intro l r e
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons => exact (List.cons_ne_nil _ _ e.symm).elim
  | cons a l ih =>
    cases r with
    | nil => exact (List.cons_ne_nil _ _ e).elim
    | cons b r =>
      change WordList.cons (k a) (listKey k l) = WordList.cons (k b) (listKey k r) at e
      have x := congrArg WordList.head e
      have y := congrArg WordList.tail e
      rw [WordList.head_cons,WordList.head_cons] at x
      rw [WordList.tail_cons,WordList.tail_cons] at y
      rw [h x,ih y]

theorem owner_injective : Function.Injective owner := by
  have hr : Function.Injective route := list_injective digit_injective
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [owner] at h
  · simp [owner] at h
  · simp only [owner,List.cons.injEq,true_and] at h
    exact congrArg some (duo_injection hr triple_injective h)

end Polylog.Exact.EventBits
