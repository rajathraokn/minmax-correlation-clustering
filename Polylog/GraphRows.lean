import Polylog.GraphKeys

namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

variable {V : Type} (k : Var V → Word)

def equal (x y : Word) : Word :=
  WordList.cons (minus x y) (WordList.cons (minus y x) [])

def atMost (x y : Word) : Word := WordList.cons (minus x y) []

noncomputable def equal_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => equal (f x) (g x)) :=
  WordList.cons_computes (minus_machine a b)
    (WordList.cons_computes (minus_machine b a) (const_computes []))

noncomputable def atMost_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => atMost (f x) (g x)) :=
  WordList.cons_computes (minus_machine a b) (const_computes [])

theorem equal_eq (x y : Aff V) : equal (row k x) (row k y) = rows k (eqRow x y) := by
  rw [equal,minus_eq,minus_eq]
  rfl

theorem atMost_eq (x y : Aff V) : atMost (row k x) (row k y) = rows k (leRow x y) := by
  rw [atMost,minus_eq]
  rfl

theorem append_rows (r s : Rows V) : rows k r ++ rows k s = rows k (r ++ s) := by
  rw [rows,rows,rows,List.map_append,WordList.encode_append]

theorem each_eq [LinearOrder V] {f : Word → Word} {ctx : Word}
    (vs : Finset V) (src : V → Word) (out : V → Rows V)
    (ok : ∀ i ∈ vs, f (pairBits (ctx,src i)) = rows k (out i)) :
    collect f ctx (WordList.encode (vs.sort.map src)) = rows k (each vs out) :=
  collect_eq (f := f) (c := ctx) (vs.sort (· ≤ ·)) src (row k) out (fun i hi => ok i ((Finset.mem_sort ..).mp hi))

def listKey (c : V → Word) (l : List V) := WordList.encode (l.map c)
def setKey [LinearOrder V] (c : V → Word) (s : Finset V) := listKey c s.sort

def crossInner (x : Word) := walk id (discardPrefix x) (extractPrefix x)
noncomputable def crossInner_machine : PolyComputes crossInner :=
  walk_machine id_computes discardPrefix_computes extractPrefix_computes

noncomputable def cross (xs ys : Word) := collect crossInner ys xs
noncomputable def cross_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => cross (f x) (g x)) :=
  collect_machine crossInner_machine b a

theorem cross_eq {A B : Type} (a : A → Word) (b : B → Word) (l : List A) (r : List B) :
    cross (listKey a l) (listKey b r) = listKey (duo a b) (l.product r) := by
  change _ = listKey (duo a b) (l.flatMap fun i => r.map (Prod.mk i))
  refine collect_eq l a (duo a b) (fun i => r.map (Prod.mk i)) (fun i _ => ?_)
  simp only [crossInner,discardPrefix_pairBits,extractPrefix_pairBits,walk,listKey,
    WordList.mapWith_encode,List.map_map,Function.comp_def,duo,id_eq]

end Polylog.Exact.Compile
