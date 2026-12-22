import Polylog.GraphCost

namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

def hardEdge (x : Word) := equal (entry (Nat.bits 0) x) (literal (BinaryRational.encode 1))

noncomputable def hardEdge_machine : PolyComputes hardEdge :=
  equal_machine (entry_machine (const_computes (Nat.bits 0)) id_computes)
    (literal_machine (const_computes (BinaryRational.encode 1)))

variable {V : Type} (c : V → Word) (G : Graph V) (B : ℚ)

theorem hardEdge_eq (u v : V) :
    hardEdge (pairBits (c u,c v)) = rows (varKey c) (eqRow (Aff.entry 0 u v) (Aff.lit 1)) := by
  rw [hardEdge,entry_eq c,literal_eq (varKey c),equal_eq]

noncomputable def hardSite (x : Word) :=
  let s := discardPrefix x
  collect hardEdge (extractPrefix s) (discardPrefix (discardPrefix s))

noncomputable def hardSite_machine : PolyComputes hardSite :=
  collect_machine hardEdge_machine (first discardPrefix_computes)
    (second (second discardPrefix_computes))

variable [LinearOrder V] [DecidableRel G.hard]

def hardRows (u : V) :=
  each (G.verts.filter (G.hard u)) (fun v => eqRow (Aff.entry 0 u v) (Aff.lit 1))

theorem hardSite_eq (u : V) :
    hardSite (pairBits ([],site c G u)) = rows (varKey c) (hardRows G u) := by
  simp only [hardSite,site,discardPrefix_pairBits,extractPrefix_pairBits]
  exact each_eq (varKey c) _ c (fun v => eqRow (Aff.entry 0 u v) (Aff.lit 1))
    (fun v _ => hardEdge_eq c u v)

noncomputable def rootRows (w b : Word) :=
  equal (mass (Nat.bits 0)) (literal (BinaryRational.encode 1)) ++
    collect cost b w ++ collect hardSite [] w

noncomputable def rootRows_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => rootRows (f x) (g x)) :=
  let fixed := equal (mass (Nat.bits 0)) (literal (BinaryRational.encode 1))
  ((const_computes fixed).append (collect_machine cost_machine b a)).append
    (collect_machine hardSite_machine (const_computes []) a)

theorem rootRows_eq :
    rootRows (graph c G) (BinaryRational.encode B) = rows (varKey c) (root G B) := by
  have pay := each_eq (varKey c) (f := cost) (ctx := BinaryRational.encode B) G.verts
    (site c G) (fun u => leRow (Aff.total G.verts (contribution G u)) (Aff.lit B))
    (fun u _ => cost_eq c G B u)
  have cut := each_eq (varKey c) (f := hardSite) (ctx := []) G.verts
    (site c G) (hardRows G) (fun u _ => hardSite_eq c G u)
  rw [rootRows,graph,listKey,mass_eq c,literal_eq (varKey c),equal_eq,pay,cut,
    append_rows,append_rows]
  rfl

end Polylog.Exact.Compile
