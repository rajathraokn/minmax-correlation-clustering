import Polylog.WindowRun

/-! A valid page passes the capacity test for every window. Emit one block of consecutive slot ranks per opponent without repeating that test. -/

namespace Polylog.Exact.IssueBits
open Compile Work Fund Anchor Padded
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open ScaleInput (node)
open SparseBits (after)
attribute [local irreducible] Shared.LP.Model.run Shared.LP.jointAnswer Samples.offset

section
theorem numbers {V : Type} [DecidableEq V] (l : List V) (nd : l.Nodup) :
    (List.finRange l.length).map Fin.val = l.map l.idxOf := by
  apply List.ext_getElem
  · simp
  · intro i h _
    rw [List.getElem_map,List.getElem_map,nd.idxOf_getElem]
    simp

theorem rank_blocks {V : Type} [DecidableEq V] (l : List V) (nd : l.Nodup)
    (j : ℕ) (c : V) (m : ℕ) :
    ((List.finRange l.length).product (List.range m)).map
        (fun i => Ticket.window j c i.1.val i.2) =
      l.flatMap (fun v => (List.range m).map (Ticket.window j c (l.idxOf v))) := by
  have e := congrArg (fun ks : List ℕ =>
    ks.flatMap (fun k => (List.range m).map (Ticket.window j c k))) (numbers l nd)
  simpa only [List.flatMap_map,List.product,List.map_flatMap,List.map_map,Function.comp_def] using e

variable {V : Type} [DecidableEq V] {D : Page V} {P : Plan V} {r : Request V}
    (h : D.Matches P r) {j : ℕ} (a : D.T.active j)

def serial (j : ℕ) (c : V) (q m : ℕ) := (List.range m).map (Ticket.window j c q)

def block (j : ℕ) (F : Scene V) (T : Table V) (q : V × V) :=
  serial j q.1 ((opponents F q.1).idxOf q.2) (T.slots-8*T.H)

include h a in
theorem window_blocks (c : V) :
    D.windows j c = (opponents (D.T.F j) c).flatMap
      (fun v => block j (D.T.F j) (D.A j) (c,v)) := by
  rw [h.windows a c]
  exact rank_blocks (opponents (D.T.F j) c) (List.nodup_dedup _) j c _
end

/-! The joint pair list already has the required order. Projecting each row gives the opponents in precisely their ticket order. -/

section
theorem grouped {V : Type} (l r : List V) (good : V → Bool) (test : V → V → Bool) :
    (l.product r).filter (fun p => good p.1 && test p.1 p.2) =
      (l.filter good).flatMap (fun c => (r.filter (test c)).map (Prod.mk c)) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have step : (c::l).product r = r.map (Prod.mk c) ++ l.product r := rfl
    rw [step,List.filter_append,ih]
    cases e : good c <;> simp [e,List.filter_map,Function.comp_def]

variable {V : Type} [DecidableEq V] (F : Scene V) (T : Table V)

def keep (c : V) := decide (c ∈ F.anchors ∧ (F.localSet c).card ≤ T.s)

theorem order_rows (nd : F.order.Nodup) :
    (T.pairOrder F).map Subtype.val =
      (F.order.filter (keep F T)).dedup.flatMap
        (fun c => (opponents F c).map (Prod.mk c)) := by
  let l := F.order.product F.order
  let xs := l.filterMap fun x => if h : x ∈ T.pairs F then some (⟨x,h⟩ : T.PairId F) else none
  have proj : xs.map Subtype.val = l.filter (fun x => decide (x ∈ T.pairs F)) :=
    QueryBits.val_filter (T.pairs F) l
  have unique : xs.Nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [proj]
    exact (nd.product nd).filter _
  let test (c v : V) := decide (v ∈ F.tests c)
  have opp (c : V) : opponents F c = F.order.filter (test c) := (nd.filter _).dedup
  change xs.dedup.map Subtype.val = _
  rw [unique.dedup,proj,(nd.filter _).dedup]
  simp only [opp]
  rw [← grouped]
  refine List.filter_congr fun p _ => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [keep,test,Table.pairs,Finset.mem_filter,Finset.mem_product,Scene.tests,
    decide_eq_true_eq,Bool.and_eq_true]
  tauto
end

/-! Prepend the old ticket only when the level has a successor. Every remaining ticket is generated directly from a query pair. -/

section
variable {V : Type} [DecidableEq V] {D : Page V} {P : Plan V} {r : Request V}
    (h : D.Matches P r) {j : ℕ} (a : D.T.active j)
include h a

theorem tickets_at (nd : (D.T.F j).order.Nodup) :
    let F := D.T.F j
    let T := D.A j
    D.ticketsAt j = (if j < D.T.m then [Ticket.old j] else []) ++
      ((T.pairOrder F).map Subtype.val).flatMap (block j F T) := by
  dsimp only [Page.ticketsAt]
  rw [order_rows _ _ nd,List.flatMap_assoc]
  simp only [List.flatMap_map]
  exact congrArg (fun f => (if j < D.T.m then [Ticket.old j] else []) ++
    ((D.T.F j).order.filter (keep (D.T.F j) (D.A j))).dedup.flatMap f)
    (funext (window_blocks h a))
end

end Polylog.Exact.IssueBits
