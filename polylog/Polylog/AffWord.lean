import Polylog.GridTags

/-! Arithmetic on unaggregated affine forms. Concatenating term lists
avoids touching the identifiers and handles zero coefficients too. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open BinaryRational (mulWords addWords mulWords_computes addWords_computes mulWords_pair addWords_pair)
variable {V : Type} (k : Var V → Word)

def plus (x y : Word) : Word :=
  pairBits (extractPrefix x ++ extractPrefix y,
    addWords (pairBits (discardPrefix x,discardPrefix y)))

noncomputable def plus_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => plus (f x) (g x)) :=
  ((first a).append (first b)).pair (after ((second a).pair (second b)) addWords_computes)

theorem plus_eq (a b : Aff V) : plus (row k a) (row k b) = row k (a.add b) := by
  simp only [plus,row,extractPrefix_pairBits,discardPrefix_pairBits,addWords_pair,
    Aff.add,terms,List.map_append,WordList.encode_append]

def literal (c : Word) := pairBits ([],c)

noncomputable def literal_machine {f : Word → Word} (m : PolyComputes f) :
    PolyComputes (fun x => literal (f x)) := (const_computes []).pair m

theorem literal_eq (r : ℚ) : literal (BinaryRational.encode r) = row k (Aff.lit r) := rfl

def multiplyTerm (x : Word) := pairBits (extractPrefix (discardPrefix x),
    mulWords (pairBits (extractPrefix x,discardPrefix (discardPrefix x))))

noncomputable def multiplyTerm_machine : PolyComputes multiplyTerm :=
  (first discardPrefix_computes).pair
    (after (extractPrefix_computes.pair (second discardPrefix_computes)) mulWords_computes)

def times (c x : Word) := pairBits (walk multiplyTerm c (extractPrefix x),
  mulWords (pairBits (c,discardPrefix x)))

noncomputable def times_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => times (f x) (g x)) :=
  (walk_machine multiplyTerm_machine a (first b)).pair
    (after (a.pair (second b)) mulWords_computes)

theorem times_eq (c : ℚ) (a : Aff V) :
    times (BinaryRational.encode c) (row k a) = row k (a.times c) := by
  simp only [times,multiplyTerm,walk,row,terms,term,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.mapWith_encode,List.map_map,Function.comp_def,mulWords_pair,Aff.times]

def minus (x y : Word) := plus x (times (BinaryRational.encode (-1)) y)

noncomputable def minus_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => minus (f x) (g x)) :=
  plus_machine a (times_machine (const_computes (BinaryRational.encode (-1))) b)

theorem minus_eq (a b : Aff V) : minus (row k a) (row k b) = row k (a.sub b) := by
  rw [minus,times_eq,plus_eq,Aff.sub]

end Polylog.Exact.Compile
