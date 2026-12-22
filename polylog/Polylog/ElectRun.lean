import Polylog.PriorRun

/-! Use the earlier word-list search for selection and universal tests. Only the predicate values on the enumerated rows matter. -/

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

section
noncomputable def firstCode (p : Word → Bool) (env keys : Word) :=
  WordList.Find.run p (pairBits (env,keys))

noncomputable def firstCode_machine {p : Word → Bool} {a b : Word → Word}
    (m : PolyComputes (fun w => [p w])) (env : PolyComputes a) (keys : PolyComputes b) :
    PolyComputes (fun w => firstCode p (a w) (b w)) :=
  after (env.pair keys) (WordList.Find.run_computes m)

theorem firstCode_eq {A : Type} {p : Word → Bool} {env : Word}
    (f : A → Word) (xs : List A) (q : A → Bool)
    (test : ∀ i ∈ xs, p (pairBits (env,f i)) = q i) :
    firstCode p env (listKey f xs) = optionEncode ((xs.find? q).map f) := by
  rw [firstCode,listKey,WordList.Find.run_encode]
  exact congrArg optionEncode (MarkBits.find_eq xs f q _ test)

noncomputable def everyRow (p : Word → Bool) (env keys : Word) :=
  decide (firstCode (fun w => !(p w)) env keys = [])

noncomputable def everyRow_machine {p : Word → Bool} {a b : Word → Word}
    (m : PolyComputes (fun w => [p w])) (env : PolyComputes a) (keys : PolyComputes b) :
    PolyComputes (fun w => [everyRow p (a w) (b w)]) :=
  after (firstCode_machine (FeeBits.not_machine m) env keys) isEmpty_computes

theorem everyRow_eq {A : Type} {p : Word → Bool} {env : Word}
    (f : A → Word) (xs : List A) (q : A → Bool)
    (test : ∀ i ∈ xs, p (pairBits (env,f i)) = q i) :
    everyRow p env (listKey f xs) = xs.all q := by
  have none (o : Option A) : optionEncode (o.map f) = [] ↔ o = none := by
    cases o <;> simp [optionEncode]
  apply Bool.eq_iff_iff.mpr
  rw [everyRow,decide_eq_true_eq,firstCode_eq f xs (fun i => !(q i))
    (fun i hi => congrArg Bool.not (test i hi)),none,List.find?_eq_none,List.all_eq_true]
  simp
end

/-! Only active levels are available to the bit program. Removing the other levels preserves the first accepted triple, including the case in which none is accepted. -/

section
theorem left_filter {A B : Type} (p : A → Bool) (xs : List A) (ys : List B) :
    (xs.filter p).product ys = (xs.product ys).filter (fun x => p x.1) := by
  induction xs with
  | nil => simp [List.product]
  | cons x xs ih =>
    change ((x :: xs).filter p).product ys =
      ((ys.map (Prod.mk x)) ++ xs.product ys).filter (fun z => p z.1)
    rw [List.filter_append,List.filter_map]
    cases h : p x
    · simp [h,Function.comp_def,ih]
    · simp only [List.filter_cons,h,↓reduceIte,Function.comp_def,List.filter_true]
      rw [← ih]
      rfl

section
variable {V : Type} [LinearOrder V] (D : Page V)

def liveRows := (priorLevels D).product (D.T.order.product D.T.order)

omit [LinearOrder V] in
theorem all_triples :
    D.T.candidates = (List.range (D.T.m+1)).product (D.T.order.product D.T.order) := by
  simp only [Anchor.Series.candidates,List.product,List.map_flatMap,List.map_map,Function.comp_def]

theorem first_live (Z : Finset V) :
    (liveRows D).find? (D.T.check Z) = D.T.select Z := by
  rw [liveRows,priorLevels,left_filter,← all_triples,List.find?_filter,Anchor.Series.select]
  congr 1
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨And.right,fun e => ⟨((D.T.check_iff Z t.1 t.2.1 t.2.2).mp e).live,e⟩⟩
end
end

/-! Reconstruct the request order from the last row of the supplier tape. Search the exact product in level, center and anchor order. -/

section
noncomputable def requestOrder (data : Word) :=
  lastSet (vertices (items (items data))) (discardPrefix (context data))

noncomputable def requestOrder_machine {a : Word → Word} (m : PolyComputes a) :
    PolyComputes (fun w => requestOrder (a w)) :=
  lastSet_machine (after (after (after m items_computes) items_computes) vertices_machine)
    (second (after m context_computes))

noncomputable def ballot (b : ℕ) (data : Word) :=
  let ys := requestOrder data
  cross (liveKeys b data) (cross ys ys)

noncomputable def ballot_machine (b : ℕ) {a : Word → Word} (m : PolyComputes a) :
    PolyComputes (fun w => ballot b (a w)) :=
  let ys := requestOrder_machine m
  cross_machine (liveKeys_machine b m) (cross_machine ys ys)

noncomputable def elect (b : ℕ) (p : Word → Bool) (data live : Word) :=
  firstCode p (pairBits (data,live)) (ballot b data)

noncomputable def elect_machine (b : ℕ) {p : Word → Bool} {a c : Word → Word}
    (m : PolyComputes (fun w => [p w])) (data : PolyComputes a) (live : PolyComputes c) :
    PolyComputes (fun w => elect b p (a w) (c w)) :=
  firstCode_machine m (data.pair live) (ballot_machine b data)

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    {D : Page V}

def pickCode (q : Anchor.Series.Pick V) := duo Nat.bits (duo node node) q

theorem requestOrder_eq (full : G.verts = Finset.univ) (L : EventLog V)
    (done : (source u.ready).prepare = .ok D) :
    requestOrder (desc L u) = listKey node D.T.order := by
  obtain ⟨f,rfl,_⟩ := Sheet.prepared u.ready done
  have xs := (vertices_eq node G).trans (congrArg (setKey node) full)
  simp only [requestOrder,desc,items_pack,context_pack,discardPrefix_pairBits,xs,lastSet_eq,
    u.ready.last]
  rfl

theorem ballot_eq (full : G.verts = Finset.univ) (good : Compute.Good G b k L)
    (done : (source u.ready).prepare = .ok D) :
    ballot b (desc L u) = listKey pickCode (liveRows D) := by
  dsimp only [ballot]
  rw [requestOrder_eq full L done,liveKeys_eq good done,cross_eq,cross_eq]
  rfl

theorem elect_eq (full : G.verts = Finset.univ) (good : Compute.Good G b k L)
    (done : (source u.ready).prepare = .ok D) (Z : Finset V) {p : Word → Bool}
    (ok : ∀ j, D.T.active j → ∀ v ∈ D.T.order, ∀ c ∈ D.T.order,
      p (pairBits (pairBits (desc L u,setKey node Z),pickCode (j,v,c))) = D.T.check Z (j,v,c)) :
    elect b p (desc L u) (setKey node Z) = optionEncode ((D.T.select Z).map pickCode) := by
  rw [elect,ballot_eq full good done,← first_live]
  apply firstCode_eq
  rintro ⟨j,v,c⟩ mem
  obtain ⟨hj,hpair⟩ := List.mem_product.mp mem
  obtain ⟨hv,hc⟩ := List.mem_product.mp hpair
  exact ok j (of_decide_eq_true (List.mem_filter.mp hj).2) v hv c hc
end

end Polylog.Exact.ReadBits
