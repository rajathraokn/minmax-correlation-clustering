import Polylog.FlatCommit

/-! One attempt at a fixed accuracy. Materialize the exact answer and retain every query on failure. On success leave the parent unchanged. -/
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

open Work Anchor
open ScaleInput (node node_injective)
open JointBits (source)
attribute [local instance] formHard
open Fund.Packed (axes store answerWord)

noncomputable def respond (w : Word) :=
  let ans := extractPrefix w
  let x := extractPrefix (discardPrefix w)
  let p := discardPrefix (discardPrefix w)
  pairBits (ans,if ans.head?.getD false then p else commit x p)

noncomputable def respond_machine : PolyComputes respond :=
  let a := extractPrefix_computes
  let x := first discardPrefix_computes
  let p := second discardPrefix_computes
  a.pair ((after a head_computes).cond p (commit_machine x p))

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (t : Table V) (h : F.Valid G B)
    (Y : Finset V) (U : t.PairId F → Net V) (W : Finset V) (P : Net V)

def attemptInput :=
  pairBits (source node (duo node node) (t.form h) Y (t.pairOrder F) U,chunk node W P)

def parentAfter (z : Shared.LP.Answer (Fund.Packed.Axis V)) :=
  if z.isSome then P else t.repair h Y U P

theorem respond_eq (full : G.verts = Finset.univ) (z : Shared.LP.Answer (Fund.Packed.Axis V)) :
    respond (pairBits (answerWord (store (axes V) z),attemptInput t h Y U W P)) =
      pairBits (answerWord (store (axes V) z),chunk node W (parentAfter t h Y U P z)) := by
  simp only [respond,extractPrefix_pairBits,discardPrefix_pairBits,attemptInput,repair_eq t h full]
  cases z <;> rfl

attribute [local irreducible] Model.run Decision

theorem uniform_attempt (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V} [DecidableRel G.hard]
      {B : ℚ} (t : Table V) (h : F.Valid G B), G.verts = Finset.univ →
      ∀ (Y : Finset V) (U : t.PairId F → Net V) (W : Finset V) (P : Net V),
      (∀ i, Net.Legal G B Y (U i)) →
      let m := (chooseScale G.verts.card b).meshSize
      let z := t.attempt h Y U m
      run (attemptInput t h Y U W P) =
        pairBits (answerWord (store (axes V) z),chunk node W (parentAfter t h Y U P z)) ∧
      Decision (Y ×ˢ ((t.pairs F) ×ˢ Y)) m
        ((t.form h).space Y (fun i => (U i).model G B Y)) z := by
  obtain ⟨g,⟨hg⟩,eq⟩ := JointBits.history_spec b hb
  let stage := (after extractPrefix_computes hg).pair id_computes
  refine ⟨_,⟨after stage respond_machine⟩,?_⟩
  intro V ord ft F G rel B t h full Y U W P ok
  have nn : 0 ≤ (t.form h).E := by
    change 0 ≤ F.radius / 4096
    have := h.pos
    unfold Scene.radius
    positivity
  have a := (eq node node_injective (t.form h) full Y (t.pairOrder F) U (t.covers h) nn ok).1
  have start : extractPrefix (attemptInput t h Y U W P) =
      source node (duo node node) (t.form h) Y (t.pairOrder F) U := extractPrefix_pairBits ..
  refine ⟨?_,t.attempted h Y U _ ok⟩
  rw [start,a]
  exact respond_eq t h Y U W P full _

end Polylog.Exact.FlatNet
