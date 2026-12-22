import Polylog.GraphDen

/-! Scale by the common denominator and add both signs to compute
the budget search endpoint. All values use binary natural arithmetic. -/
namespace Polylog.Exact.ScaleInput
open Shared.LP Work
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Compile
open SparseBits (after)
open BinaryArithmetic
attribute [local irreducible] WordList.mapWith
open BinaryRational (denominator denominator_computes denominator_encode)
open BinaryBoundedDecision (numAbs numAbs_computes numAbs_encode)

def ticks (d x : Word) := prod (numAbs x) (value d / value (denominator x)).bits

noncomputable def ticks_machine {f g : Word → Word} (hd : PolyComputes f) (hw : PolyComputes g) :
    PolyComputes (fun x => ticks (f x) (g x)) :=
  NatOps.mul (after hw numAbs_computes) (NatOps.div hd (after hw denominator_computes))

theorem ticks_eq (d : ℕ) {w : ℚ} (nn : 0 ≤ w) :
    ticks d.bits (BinaryRational.encode w) = (Units.ticks d w).bits := by
  have n := Rat.num_nonneg.mpr nn
  have abs : w.num.natAbs = w.num.toNat := by omega
  rw [ticks,numAbs_encode,denominator_encode,value_bits,value_bits,prod_eq,abs,Units.ticks]

def both (x : Word) :=
  let d := extractPrefix x
  let w := discardPrefix (discardPrefix x)
  add (ticks d (extractPrefix w)) (ticks d (discardPrefix w))

noncomputable def both_machine : PolyComputes both :=
  let w := second discardPrefix_computes
  NatOps.add (ticks_machine extractPrefix_computes (first w))
    (ticks_machine extractPrefix_computes (second w))

noncomputable def rowCost (x : Word) :=
  let w := extractPrefix (discardPrefix (discardPrefix x))
  NaturalArray.sumWords (walk both (extractPrefix x) w)

noncomputable def rowCost_machine : PolyComputes rowCost :=
  let w := first (second discardPrefix_computes)
  let proof := after (walk_machine both_machine extractPrefix_computes w) NaturalArray.sumWords_computes
  proof

noncomputable def high (w : Word) := Maximum.maxWord (walk rowCost (den w) w)

noncomputable def high_machine : PolyComputes high :=
  let proof := after (walk_machine rowCost_machine den_machine id_computes) Maximum.max_machine
  proof

variable {V : Type} (c : V → Word) (G : Graph V)

def pay (u v : V) :=
  Units.ticks (Units.den G) (G.pos u v) + Units.ticks (Units.den G) (G.neg u v)

theorem both_eq (u v : V) :
    both (pairBits ((Units.den G).bits,weight c G u v)) = (pay G u v).bits := by
  simp only [both,weight,discardPrefix_pairBits,extractPrefix_pairBits,
    ticks_eq _ (G.pos_nn u v),ticks_eq _ (G.neg_nn u v),add_eq,pay]

variable [LinearOrder V] [DecidableRel G.hard]

theorem rowCost_eq (u : V) :
    rowCost (pairBits ((Units.den G).bits,site c G u)) = (∑ v ∈ G.verts, pay G u v).bits := by
  simp only [rowCost,site,extractPrefix_pairBits,discardPrefix_pairBits,links,listKey]
  rw [walk_eq (G.verts.sort (· ≤ ·)) (weight c G u) (fun v => (pay G u v).bits)
    (fun v _ => both_eq c G u v)]
  exact sum_eq G.verts (pay G u)

theorem high_eq_graph : high (graph c G) = (Units.hi G).bits := by
  rw [high,den_eq,graph,listKey,walk_eq (G.verts.sort (· ≤ ·)) (site c G)
    (fun u => (∑ v ∈ G.verts, pay G u v).bits) (fun u _ => rowCost_eq c G u)]
  exact high_eq G.verts (fun u => ∑ v ∈ G.verts, pay G u v)

end Polylog.Exact.ScaleInput
