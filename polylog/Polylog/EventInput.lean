import Polylog.EventRows

/-! A single journal and a list of domain names suffice to recover every varying forest for the joint solver. -/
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

open Anchor Fund.Sheet
attribute [local instance] FlatNet.formHard

noncomputable def expand (x : Word) :=
  let env := accum x
  let src := accum env
  let ys := materialize (items env) (context env) (extractPrefix src) (discardPrefix src)
  pack (items x) (context x) ys

noncomputable def expand_machine : PolyComputes expand :=
  let env := accum_computes
  let src := after env accum_computes
  let ys := materialize_machine (after env items_computes) (after env context_computes)
    (first src) (second src)
  pack_computes items_computes context_computes ys

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {F : Scene V} {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)
    (a : Route) (j r : ℕ) (l : EventLog V) (depth : ℕ)

def templates :=
  listKey (template node (fun u : t.PairId F => duo node node u.val) (t.form p).Q) (t.pairOrder F)

def domains := listKey (fun i => setKey node (S.Y i)) (List.range (S.N+1))

def input :=
  pack (TrackBits.rawParams t.K t.width depth) (JointBits.common t p)
    (pack (group a j r) (templates t p) (pairBits (journal node l,domains S)))

theorem expand_eq (time : S.N ≤ l.length)
    (read : ∀ i (u : t.PairId F), S.forest i u.val =
      l.read (l.length-S.N+i) (some (a,j,r,(t.pairOrder F).idxOf u))) :
    expand (input S t p a j r l depth) = TrackBits.input S t p depth := by
  have unique : (t.pairOrder F).Nodup := List.nodup_dedup _
  let packets := fun i => listKey
    (JointBits.packet node (duo node node) (t.form p) (S.Y i) (S.nets t F i)) (t.pairOrder F)
  have e := materialize_eq (group a j r) (templates t p) (journal node l) S.N
    (fun i => setKey node (S.Y i)) packets
    (fun i => fill_eq node (fun u : t.PairId F => duo node node u.val) (t.form p).Q
      (t.pairOrder F) unique a j r (S.Y i) l
      S.N i time (S.nets t F i) (read i))
  simp only [expand,input,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,domains,e]
  rfl

end Polylog.Exact.EventBits
