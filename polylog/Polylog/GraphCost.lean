import Polylog.GraphInput

namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold

def charge (x : Word) :=
  let v := extractPrefix (discardPrefix x)
  let w := discardPrefix (discardPrefix x)
  let a := entry (Nat.bits 0) (pairBits (extractPrefix x,v))
  plus (times (extractPrefix w) a)
    (times (discardPrefix w) (minus (literal (BinaryRational.encode 1)) a))

noncomputable def charge_machine : PolyComputes charge :=
  let v := first discardPrefix_computes
  let w := second discardPrefix_computes
  let a := entry_machine (const_computes (Nat.bits 0)) (extractPrefix_computes.pair v)
  let b := literal_machine (const_computes (BinaryRational.encode 1))
  plus_machine (times_machine (first w) a) (times_machine (second w) (minus_machine b a))

variable {V : Type} (c : V → Word) (G : Graph V) (B : ℚ)

def contribution (u v : V) :=
  (Aff.times (G.pos u v) (Aff.entry 0 u v)).add
    (Aff.times (G.neg u v) ((Aff.lit 1).sub (Aff.entry 0 u v)))

theorem charge_eq (u v : V) :
    charge (pairBits (c u,weight c G u v)) = row (varKey c) (contribution G u v) := by
  simp only [charge,weight,discardPrefix_pairBits,extractPrefix_pairBits,entry_eq c,
    literal_eq (varKey c),minus_eq,times_eq,plus_eq,contribution]

noncomputable def cost (x : Word) :=
  let s := discardPrefix x
  atMost (total charge (extractPrefix s) (extractPrefix (discardPrefix s)))
    (literal (extractPrefix x))

noncomputable def cost_machine : PolyComputes cost :=
  let s := discardPrefix_computes
  atMost_machine (total_machine charge_machine (first s) (first (second s)))
    (literal_machine extractPrefix_computes)

variable [LinearOrder V] [DecidableRel G.hard]

theorem cost_eq (u : V) :
    cost (pairBits (BinaryRational.encode B,site c G u)) =
      rows (varKey c) (leRow (Aff.total G.verts (contribution G u)) (Aff.lit B)) := by
  have t := total_eq (varKey c) (f := charge) (ctx := c u) G.verts (weight c G u)
    (contribution G u) (fun v _ => charge_eq c G u v)
  simp only [cost,site,links,listKey,extractPrefix_pairBits,discardPrefix_pairBits,
    t,literal_eq (varKey c),atMost_eq]

end Polylog.Exact.Compile
