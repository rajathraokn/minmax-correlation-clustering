import Polylog.GraphEdge

/-! A base clause has a block number and a vertex list. An edge has
two block numbers and two vertex lists. The Boolean tag selects the
matching constructor, including when a vertex list is empty. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Clause)

variable {V : Type} [LinearOrder V] (c : V → Word)

def clause : Clause V → Word
  | .base i Y => pairBits ([true],pairBits (i.bits,setKey c Y))
  | .edge i j q => pairBits ([false],pairBits (pairBits (i.bits,j.bits),
      pairBits (setKey c q.A,setKey c q.D)))

noncomputable def emitOne (x : Word) :=
  let env := extractPrefix x
  let g := extractPrefix env
  let h := discardPrefix x
  let body := discardPrefix h
  let u := extractPrefix body
  let v := discardPrefix body
  if (extractPrefix h).head?.getD false then basicRows g (discardPrefix env) u v else
    edgeRows (vertices g) (extractPrefix u) (discardPrefix u) (extractPrefix v) (discardPrefix v)

noncomputable def emitOne_machine : PolyComputes emitOne :=
  let g := first extractPrefix_computes
  let b := second extractPrefix_computes
  let tag := after (first discardPrefix_computes) head_computes
  let rest := second discardPrefix_computes
  let u := first rest
  let v := second rest
  let basic := basicRows_machine g b u v
  let edge := edgeRows_machine (after g vertices_machine) (first u) (second u) (first v) (second v)
  tag.cond basic edge

noncomputable def emitMany (g b w : Word) := collect emitOne (pairBits (g,b)) w

noncomputable def emitMany_machine {g b w : Word → Word} (a : PolyComputes g)
    (n : PolyComputes b) (h : PolyComputes w) :
    PolyComputes (fun x => emitMany (g x) (b x) (w x)) :=
  collect_machine emitOne_machine (a.pair n) h

variable [Fintype V] (G : Graph V) [DecidableRel G.hard]
    (hc : Function.Injective c) (full : G.verts = Finset.univ)
include hc full

theorem emitOne_eq (B : ℚ) (t : Clause V) :
    emitOne (pairBits (pairBits (graph c G,BinaryRational.encode B),clause c t)) =
      rows (varKey c) (emit G B t) := by
  cases t with
  | base i Y =>
    simp only [emitOne,clause,extractPrefix_pairBits,discardPrefix_pairBits,List.head?_cons,
      Option.getD_some,ite_true,basicRows_eq c G hc full,emit]
  | edge i j q =>
    simp only [emitOne,clause,extractPrefix_pairBits,discardPrefix_pairBits,List.head?_cons,
      Option.getD_some,Bool.false_eq_true,ite_false,vertices_eq,full,edgeRows_eq,emit]

theorem emitMany_eq (B : ℚ) (l : List (Clause V)) :
    emitMany (graph c G) (BinaryRational.encode B) (listKey (clause c) l) =
      rows (varKey c) (Shared.LP.encode G B l) :=
  collect_eq l (clause c) (row (varKey c)) (emit G B) (fun t _ => emitOne_eq c G hc full B t)

end Polylog.Exact.Compile
