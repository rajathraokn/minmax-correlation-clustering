import Polylog.WordJoin

/-! A sparse LP has unaggregated rational terms. A variable may be
represented by any injective word code, even if the vertex type is
infinite. The algorithm does not have to decode the variables. -/
namespace Polylog.Exact.SparseBits
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
attribute [local irreducible] WordList.mapWith WordList.Fold.run

variable {V : Type} (k : Var V → Word)

def term (a : ℚ × Var V) : Word := pairBits (k a.2,BinaryRational.encode a.1)
def terms (l : List (ℚ × Var V)) : Word := WordList.encode (l.map (term k))
def row (r : Aff V) : Word := pairBits (terms k r.terms,BinaryRational.encode r.constant)
def rows (L : Rows V) : Word := WordList.encode (L.map (row k))
def code (L : Rows V) (p : Aff V) : Word := pairBits (rows k L,row k p)

def negate (x : Word) : Word := pairBits
  (extractPrefix (discardPrefix x),BinaryRational.negWords (discardPrefix (discardPrefix x)))

noncomputable def negate_machine : PolyComputes negate :=
  (discardPrefix_computes.comp extractPrefix_computes).pair
    ((discardPrefix_computes.comp discardPrefix_computes).comp BinaryRational.negWords_computes)

theorem negate_eq (a : ℚ × Var V) :
    negate (pairBits ([],term k a)) = term k (-1*a.1,a.2) := by
  simp only [negate,term,extractPrefix_pairBits,discardPrefix_pairBits,
    BinaryRational.negWords_encode,neg_one_mul]

/-- Add the redundant price row to include variables only mentioned
in the objective. All its terms, including pairs that cancel, matter. -/
def keeper (w : Word) :=
  pairBits (w ++ WordList.mapWith negate (pairBits ([],w)),BinaryRational.encode 0)

noncomputable def keeper_machine : PolyComputes keeper :=
  (id_computes.append (((const_computes []).pair id_computes).comp
    (WordList.mapWith_computes negate_machine))).pair (const_computes _)

theorem keeper_eq (p : Aff V) :
    keeper (terms k p.terms) = row k (p.sub p) := by
  simp only [keeper,row,terms,Aff.sub,Aff.add,Aff.times,WordList.mapWith_encode,
    List.map_append,List.map_map,Function.comp_def,negate_eq,WordList.encode_append,
    neg_one_mul,add_neg_cancel]

def retain (x : Word) :=
  extractPrefix x ++ WordList.cons (keeper (extractPrefix (discardPrefix x))) []

noncomputable def retain_machine : PolyComputes retain :=
  extractPrefix_computes.append (WordList.cons_computes
    ((discardPrefix_computes.comp extractPrefix_computes).comp keeper_machine)
    (const_computes []))

theorem retain_eq (L : Rows V) (p : Aff V) :
    retain (code k L p) = rows k (retainPrice L p) := by
  rw [retain,code,extractPrefix_pairBits,discardPrefix_pairBits]
  change rows k L ++ WordList.cons (keeper (extractPrefix (pairBits (terms k p.terms,_)))) [] = _
  rw [extractPrefix_pairBits,keeper_eq]
  simp only [rows,retainPrice,leRow,List.map_append,List.map_cons,List.map_nil,
    WordList.encode_append,WordList.encode]

end Polylog.Exact.SparseBits
