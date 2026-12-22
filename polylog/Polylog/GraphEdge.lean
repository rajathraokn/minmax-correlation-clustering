import Polylog.GraphBase

namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Query)

def link (x : Word) :=
  let ids := extractPrefix x
  let pair := discardPrefix x
  atMost (entry (discardPrefix ids) pair) (entry (extractPrefix ids) pair)

noncomputable def link_machine : PolyComputes link :=
  atMost_machine (entry_machine (second extractPrefix_computes) discardPrefix_computes)
    (entry_machine (first extractPrefix_computes) discardPrefix_computes)

noncomputable def linkRows (vs i j : Word) :=
  collect link (pairBits (i,j)) (cross vs vs)

noncomputable def linkRows_machine {v i j : Word → Word} (hv : PolyComputes v)
    (hi : PolyComputes i) (hj : PolyComputes j) :
    PolyComputes (fun x => linkRows (v x) (i x) (j x)) :=
  collect_machine link_machine (hi.pair hj) (cross_machine hv hv)

noncomputable def edgeRows (vs i j a b : Word) :=
  atMost zeroRow (mass j) ++ atMost (mass j) (mass i) ++
  atMost (minus (average i a b) (times (BinaryRational.encode 100) (insideCost i a b))) (mass j) ++
  linkRows vs i j ++
  atMost (times (BinaryRational.encode (9/10)) (mass j)) (average j a b) ++
  atMost (insideCost j a b) (times (BinaryRational.encode (1/100)) (mass j))

noncomputable def edgeRows_machine {v i j a b : Word → Word} (hv : PolyComputes v)
    (hi : PolyComputes i) (hj : PolyComputes j) (ha : PolyComputes a) (hb : PolyComputes b) :
    PolyComputes (fun x => edgeRows (v x) (i x) (j x) (a x) (b x)) :=
  let m := mass_machine hj
  let qty := (atMost_machine (const_computes zeroRow) m).append (atMost_machine m (mass_machine hi))
  let localCost := times_machine (const_computes (BinaryRational.encode 100))
    (insideCost_machine hi ha hb)
  let score := minus_machine (average_machine hi ha hb) localCost
  let bound := times_machine (const_computes (BinaryRational.encode (9/10))) m
  let cap := times_machine (const_computes (BinaryRational.encode (1/100))) m
  (((qty.append (atMost_machine score m)).append (linkRows_machine hv hi hj)).append
    (atMost_machine bound (average_machine hj ha hb))).append
    (atMost_machine (insideCost_machine hj ha hb) cap)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)

theorem linkRows_eq (i j : ℕ) :
    linkRows (setKey c Finset.univ) i.bits j.bits =
      rows (varKey c) (each Finset.univ fun u => each Finset.univ fun v =>
        leRow (Aff.entry j u v) (Aff.entry i u v)) := by
  refine span2 c (f := link) (ctx := pairBits (i.bits,j.bits)) Finset.univ Finset.univ
    (fun u v => leRow (Aff.entry j u v) (Aff.entry i u v)) (fun u v => ?_)
  simp only [link,extractPrefix_pairBits,discardPrefix_pairBits,entry_eq c,atMost_eq]

theorem edgeRows_eq (i j : ℕ) (q : Query V) :
    edgeRows (setKey c Finset.univ) i.bits j.bits (setKey c q.A) (setKey c q.D) =
      rows (varKey c) (edge i j q) := by
  simp only [edgeRows,zeroRow,literal_eq (varKey c),mass_eq c,linkRows_eq,
    insideCost_eq c i q,insideCost_eq c j q,average_eq,times_eq,minus_eq,atMost_eq,append_rows,edge]

end Polylog.Exact.Compile
