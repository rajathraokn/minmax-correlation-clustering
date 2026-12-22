import Polylog.DirectoryRun
import Polylog.FreeRun

/-! A local update computes both counters together. Two fixed projections recover the required column representation. -/

namespace Polylog.Exact.CounterBits
open Compile Work Fund
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (after)
open WordList.Fold
open ScaleInput (node)
open ReadBits (listed listed_machine listed_eq)
open LabelBits (vector book)
open ScoreBits (cellAt cellAt_machine cellAt_eq)
attribute [local irreducible] WordList.mapWith WordList.Lookup.run

section
def splitRows (xs : Word) :=
  pairBits (walk (fun w => extractPrefix (discardPrefix w)) [] xs,
    walk (fun w => discardPrefix (discardPrefix w)) [] xs)

noncomputable def splitRows_machine : PolyComputes splitRows :=
  (walk_machine (first discardPrefix_computes) (const_computes []) id_computes).pair
    (walk_machine (second discardPrefix_computes) (const_computes []) id_computes)

def row {V : Type} (s : Ledger V) (v : V) :=
  pairBits ((s.entries v).bits,(s.payments v).bits)

theorem splitRows_eq {V : Type} [LinearOrder V] (G : Graph V) (s : Ledger V) :
    splitRows (setKey (row s) G.verts) = book G s := by
  rw [splitRows,book,LabelBits.as_set,LabelBits.as_set]
  apply congrArg₂ (fun x y => pairBits (x,y))
  · exact Compile.walk_eq (f := fun w => extractPrefix (discardPrefix w)) (c := []) G.verts.sort (row s) (fun v => (s.entries v).bits) (by
      intro v _
      rw [discardPrefix_pairBits,row,extractPrefix_pairBits])
  · exact Compile.walk_eq (f := fun w => discardPrefix (discardPrefix w)) (c := []) G.verts.sort (row s) (fun v => (s.payments v).bits) (by
      intro v _
      rw [discardPrefix_pairBits,row,discardPrefix_pairBits])
end

/-! The local test is specified only on the active set. Each inactive vertex retains both counters regardless of the computed test. -/

section
noncomputable def previous (ledger v : Word) :=
  pairBits (cellAt v (extractPrefix ledger),cellAt v (discardPrefix ledger))

noncomputable def previous_machine {a b : Word → Word} (l : PolyComputes a) (v : PolyComputes b) :
    PolyComputes (fun w => previous (a w) (b w)) :=
  (cellAt_machine v (first l)).pair (cellAt_machine v (second l))

theorem previous_eq {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    (full : G.verts = Finset.univ) (s : Ledger V) (v : V) :
    previous (book G s) (node v) = row s v := by
  rw [previous,book,extractPrefix_pairBits,discardPrefix_pairBits,cellAt_eq full,cellAt_eq full]
  rfl

noncomputable def replaceRow (f : Word → Word) (w : Word) :=
  let env := extractPrefix w
  let v := discardPrefix w
  let old := previous (accum env) v
  if listed (context env) v then f (pack (items env) v old) else old

noncomputable def replaceRow_machine {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (replaceRow f) :=
  let env := extractPrefix_computes
  let v := discardPrefix_computes
  let old := previous_machine (after env accum_computes) v
  let next := after (pack_computes (after env items_computes) v old) m
  (listed_machine (after env context_computes) v).cond next old
end

/-! Apply one shared map to the vertex names, then project its two components. This eliminates the need to zip columns or prove an index conversion. -/

section
noncomputable def refresh (f : Word → Word) (env pool ledger names : Word) :=
  splitRows (walk (replaceRow f) (pack env pool ledger) names)

noncomputable def refresh_machine {f a b c d : Word → Word} (m : PolyComputes f)
    (env : PolyComputes a) (pool : PolyComputes b) (ledger : PolyComputes c)
    (names : PolyComputes d) :
    PolyComputes (fun w => refresh f (a w) (b w) (c w) (d w)) :=
  let pass := walk_machine (replaceRow_machine m) (pack_computes env pool ledger) names
  after pass splitRows_machine

theorem refresh_eq {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    (full : G.verts = Finset.univ) {s t : Ledger V} {S : Finset V}
    {env : Word} {f : Word → Word}
    (update : ∀ v ∈ S, f (pack env (node v) (row s v)) = row t v)
    (keep : ∀ v ∉ S, row s v = row t v) :
    refresh f env (setKey node S) (book G s) (setKey node G.verts) = book G t := by
  rw [refresh,← splitRows_eq G t]
  refine congrArg splitRows (Compile.walk_eq G.verts.sort node (row t) ?_)
  intro v _
  dsimp only [replaceRow]
  rw [extractPrefix_pairBits,discardPrefix_pairBits,accum_pack,context_pack,items_pack,
    previous_eq full,listed_eq]
  simp only [decide_eq_true_eq]
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv,update v hv]
  · rw [ite_eq_right hv,keep v hv]
end

end Polylog.Exact.CounterBits
