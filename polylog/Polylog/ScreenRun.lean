import Polylog.PanelRun

/-! Test membership in a listed set and density throughout the remaining set. All point lookups refer to the ambient matrix. -/

namespace Polylog.Exact.ReadBits
open Compile Work Fund Fund.Dialogue
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open SizeBits (pairLimit pair_size)
open ScaleInput (bagBound)
open Replay (Answer)
open Replay.Matched (lastBook)
open LabelBits (answer book vector)
open ScaleInput (node)
open ProbeBits (sieve sieve_eq sieve_machine)
open Fund.Sheet Anchor
open VisitBits (desc)
attribute [local irreducible] Reader.walk Shared.LP.Model.run Lookup.pick Schedule.Source.prepare
attribute [local instance] OldBits.planHard
open LabelBits (job legal packet PaidChildren)
open Tally (Below)
open Replay (RequestJob)
open Anchor (opponents)
open Fund.Packed (bufferWord capture)
open LevelBits (finalWord finalWord_eq finalWord_machine)
open ScaleInput (node_injective)
open WordList.Find (optionEncode)
open ProbeBits (data leQ leQ_eq leQ_machine and_machine)
open JointBits (scale scale_machine scale_eq)
attribute [local irreducible] ProbeBits.ball QueryBits.small QueryBits.rowAvg ProbeBits.leQ

section
noncomputable def listed (ys v : Word) := !(Agree.absent (pairBits (v,ys)))

noncomputable def listed_machine {a b : Word → Word} (ys : PolyComputes a) (v : PolyComputes b) :
    PolyComputes (fun w => [listed (a w) (b w)]) :=
  FeeBits.not_machine (after (v.pair ys) Agree.absent_machine)

theorem listed_eq {V : Type} [LinearOrder V] [Fintype V] (Y : Finset V) (x : V) :
    listed (setKey node Y) (node x) = decide (x ∈ Y) := by
  simp [listed,setKey,FeeBits.absent_set node node_injective,Finset.mem_sort]

noncomputable def densePoint (w : Word) :=
  let p := extractPrefix w
  let m := context p
  ProbeBits.qualifies (items m) (context m) (accum (items p)) (accum m) (discardPrefix w)

noncomputable def densePoint_machine : PolyComputes (fun w => [densePoint w]) :=
  let p := extractPrefix_computes
  let m := after p context_computes
  ProbeBits.qualifies_machine (after m items_computes) (after m context_computes)
    (after (after p items_computes) accum_computes) (after m accum_computes) discardPrefix_computes

theorem densePoint_eq {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (s : ℕ) (u : V) :
    densePoint (pairBits (snapshot F s,node u)) = Anchor.eligible F.Y F.d F.ρ F.h u := by
  simp only [densePoint,snapshot,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
    context_pack,accum_pack,ProbeBits.qualifies_eq node node_injective]

theorem everywhere_eq {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (s : ℕ)
    (Z : Finset V) :
    everyRow densePoint (snapshot F s) (setKey node Z) = true ↔
      ∀ u ∈ Z, F.h ≤ (Anchor.ball F.Y F.d F.ρ u).card := by
  rw [setKey,everyRow_eq node (Z.sort (· ≤ ·)) (Anchor.eligible F.Y F.d F.ρ F.h)
    (fun u _ => densePoint_eq F s u),List.all_eq_true]
  simp only [Finset.mem_sort,Anchor.eligible,decide_eq_true_eq]
end

/-! Evaluate both the current mean and the baseline population test on a common anchor ball. This works even before testing that the anchor was registered. -/

section
noncomputable def anchorBall (p c : Word) :=
  let old := items p
  ProbeBits.ball (items old) (context old) (scale 3 (accum old)) c

noncomputable def anchorBall_machine {a b : Word → Word} (p : PolyComputes a) (c : PolyComputes b) :
    PolyComputes (fun w => anchorBall (a w) (b w)) :=
  let old := after p items_computes
  ProbeBits.ball_machine (after old items_computes) (after old context_computes)
    (scale_machine 3 (after old accum_computes)) c

noncomputable def registered (p x c : Word) :=
  let old := items p
  let r := accum old
  let a := anchorBall p c
  leQ (QueryBits.rowAvg (items (context p)) a x) (scale 11 r) &&
    QueryBits.small (items old) (context old) (scale (2^24) r) (discardPrefix (accum p)) a

noncomputable def registered_machine {a b d : Word → Word}
    (p : PolyComputes a) (x : PolyComputes b) (c : PolyComputes d) :
    PolyComputes (fun w => [registered (a w) (b w) (d w)]) := by
  let old := after p items_computes
  let r := after old accum_computes
  let ball := anchorBall_machine p c
  let avg := QueryBits.rowAvg_machine (after (after p context_computes) items_computes) ball x
  let small := QueryBits.small_machine (after old items_computes) (after old context_computes)
    (scale_machine (2^24) r) (second (after p accum_computes)) ball
  let res := and_machine (leQ_machine avg (scale_machine 11 r)) small
  exact res

variable {V : Type} [LinearOrder V] [Fintype V] (F : Scene V) (s : ℕ) (x c : V)

theorem anchorBall_eq :
    anchorBall (snapshot F s) (node c) = setKey node (F.A c) := by
  simp only [anchorBall,snapshot,items_pack,context_pack,accum_pack,scale_eq,
    ProbeBits.ball_eq node node_injective,Scene.A]

theorem registered_eq :
    registered (snapshot F s) (node x) (node c) = true ↔
      Shared.avg (F.A c) (F.d x) ≤ 11*F.ρ ∧ (F.localSet c).card ≤ s := by
  dsimp only [registered]
  rw [anchorBall_eq]
  have small := QueryBits.small_eq node node_injective F s c
  unfold Scene.radius at small
  simp only [snapshot,items_pack,context_pack,accum_pack,discardPrefix_pairBits,scale_eq,
    QueryBits.rowAvg_eq node node_injective,leQ_eq,small,Bool.and_eq_true,decide_eq_true_eq]
end

/-! Test the five non-level conditions from the selector. The list generator has already checked that the level is active. -/

section
noncomputable def screen (p z x c : Word) :=
  listed z x && (everyRow densePoint p z &&
    (listed (extractPrefix (accum p)) c && registered p x c))

noncomputable def screen_machine {a b d e : Word → Word} (p : PolyComputes a) (z : PolyComputes b)
    (x : PolyComputes d) (c : PolyComputes e) :
    PolyComputes (fun w => [screen (a w) (b w) (d w) (e w)]) := by
  let mem := listed_machine (first (after p accum_computes)) c
  let anchor := and_machine mem (registered_machine p x c)
  let rest := and_machine (everyRow_machine densePoint_machine p z) anchor
  let res := and_machine (listed_machine z x) rest
  exact res

theorem screen_eq {V : Type} [LinearOrder V] [Fintype V] (T : Anchor.Series V)
    (Z : Finset V) (j : ℕ) (act : T.active j) (x c : V) :
    screen (snapshot (T.F j) (T.s j)) (setKey node Z) (node x) (node c) = T.check Z (j,x,c) := by
  have anchors : extractPrefix (accum (snapshot (T.F j) (T.s j))) =
      setKey node (T.F j).anchors := by
    rw [snapshot,accum_pack,extractPrefix_pairBits]
  apply Bool.eq_iff_iff.mpr
  simp only [screen,anchors,Bool.and_eq_true,listed_eq,everywhere_eq,registered_eq,
    Anchor.Series.check,decide_eq_true_eq,act,true_and]

noncomputable def predict (b : ℕ) (w : Word) :=
  let env := extractPrefix w
  let key := discardPrefix w
  let p := panelAt b (extractPrefix env) (extractPrefix key)
  screen p (discardPrefix env) (extractPrefix (discardPrefix key)) (discardPrefix (discardPrefix key))

noncomputable def predict_machine (b : ℕ) (hb : 0 < b) :
    PolyComputes (fun w => [predict b w]) :=
  let env := extractPrefix_computes
  let key := discardPrefix_computes
  let p := panelAt_machine b hb (first env) (first key)
  screen_machine p (second env) (first (second key)) (second (second key))
end

/-! Select a triple directly from the parent descriptor and the current set. The selector is uniform over all prepared pages, even if the remaining set is empty or outside the page. -/

section
noncomputable def selectAt (b : ℕ) (parent z : Word) :=
  elect b (predict b) (discardPrefix parent) z

noncomputable def selectAt_machine (b : ℕ) (hb : 0 < b) {a c : Word → Word}
    (parent : PolyComputes a) (z : PolyComputes c) :
    PolyComputes (fun w => selectAt b (a w) (c w)) :=
  elect_machine b (predict_machine b hb) (second parent) z

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V}

theorem selectAt_eq (full : G.verts = Finset.univ) (good : Compute.Good G b k L)
    (done : (source u.ready).prepare = .ok D) (n : ℕ) (Z : Finset V) :
    selectAt b (pairBits (n.bits,desc L u)) (setKey node Z) =
      optionEncode ((D.T.select Z).map pickCode) := by
  rw [selectAt,discardPrefix_pairBits]
  apply elect_eq full good done
  intro j act v _ c _
  simp only [predict,pickCode,duo,extractPrefix_pairBits,discardPrefix_pairBits,
    panelAt_eq full good done j act]
  exact screen_eq D.T Z j act v c
end

end Polylog.Exact.ReadBits
