import Polylog.GraphSpan

/-! The two query sets need not be disjoint or nonempty to compute a
mean. Cardinalities are recovered from the lists. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open BinaryRational (invWords invWords_computes invWords_encode mulWords mulWords_pair mulWords_computes)

def meanCell (x : Word) :=
  entry (extractPrefix (extractPrefix x))
    (pairBits (discardPrefix (extractPrefix x),discardPrefix x))

noncomputable def meanCell_machine : PolyComputes meanCell :=
  entry_machine (first extractPrefix_computes)
    ((second extractPrefix_computes).pair discardPrefix_computes)

noncomputable def meanLine (x : Word) :=
  let p := extractPrefix x
  total meanCell (pairBits (extractPrefix p,discardPrefix x)) (discardPrefix p)

noncomputable def meanLine_machine : PolyComputes meanLine :=
  total_machine meanCell_machine ((first extractPrefix_computes).pair discardPrefix_computes)
    (second extractPrefix_computes)

noncomputable def average (i a b : Word) :=
  times (invWords (mulWords (pairBits (card a,card b))))
    (total meanLine (pairBits (i,b)) a)

noncomputable def average_machine {i a b : Word → Word}
    (j : PolyComputes i) (x : PolyComputes a) (y : PolyComputes b) :
    PolyComputes (fun w => average (i w) (a w) (b w)) :=
  let area := after ((after x card_machine).pair (after y card_machine)) mulWords_computes
  times_machine (after area invWords_computes) (total_machine meanLine_machine (j.pair y) x)

variable {V : Type} [LinearOrder V] (c : V → Word)

theorem meanLine_eq (i : ℕ) (s : Finset V) (u : V) :
    meanLine (pairBits (pairBits (i.bits,setKey c s),c u)) =
      row (varKey c) (Aff.total s fun v => Aff.entry i u v) := by
  simp only [meanLine,extractPrefix_pairBits,discardPrefix_pairBits]
  refine total_eq (varKey c) s c (fun v => Aff.entry i u v) (fun v _ => ?_)
  rw [meanCell,extractPrefix_pairBits,discardPrefix_pairBits,extractPrefix_pairBits,
    discardPrefix_pairBits,entry_eq c]

theorem average_eq (i : ℕ) (a b : Finset V) :
    average i.bits (setKey c a) (setKey c b) = row (varKey c) (Aff.average i a b) := by
  have v := total_eq (varKey c) (f := meanLine) (ctx := pairBits (i.bits,setKey c b))
    a c (fun u => Aff.total b fun w => Aff.entry i u w) (fun u _ => meanLine_eq c i b u)
  rw [average,card_eq,card_eq,mulWords_pair,invWords_encode]
  have h : setKey c a = WordList.encode (a.sort.map c) := rfl
  rw [h,v,times_eq,Aff.average]

noncomputable def insideCost (i a b : Word) :=
  plus (average i a a) (average i b b)

noncomputable def insideCost_machine {i a b : Word → Word}
    (j : PolyComputes i) (x : PolyComputes a) (y : PolyComputes b) :
    PolyComputes (fun w => insideCost (i w) (a w) (b w)) :=
  plus_machine (average_machine j x x) (average_machine j y y)

theorem insideCost_eq (i : ℕ) (q : Shared.Query V) :
    insideCost i.bits (setKey c q.A) (setKey c q.D) = row (varKey c) (inside i q) := by
  rw [insideCost,average_eq,average_eq,plus_eq,inside]

end Polylog.Exact.Compile
