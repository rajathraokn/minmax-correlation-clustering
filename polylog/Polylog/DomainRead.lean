import Polylog.DomainFilter

/-! Recover the exact domain order used by the LP from the smaller bit mask kept in each tape entry. -/
namespace Polylog.Exact.TrackBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open Fund.Packed.Numeric (clockWords clock_machine clock_value)
open WordList.Fold

noncomputable def recover (w bs : Word) :=
  discardPrefix (WordList.Fold.run moveOne (3*Polynomial.X+2)
    (pack w [] (pairBits (bs,[]))))

noncomputable def recover_machine {f g : Word → Word} (w : PolyComputes f) (bs : PolyComputes g) :
    PolyComputes (fun x => recover (f x) (g x)) :=
  let start := pack_computes w (const_computes []) (bs.pair (const_computes []))
  second (after start (WordList.Fold.run_computes moveOne_machine (3*Polynomial.X+2)))

variable {V : Type} (c : V → Word)

theorem recover_list (l : List V) (p : V → Bool) :
    recover (listKey c l) (l.map p) = listKey c (l.filter p) := by
  let n := (pairBits (l.map p,[])).length + (WordList.encode (l.map c)).length
  rw [recover,listKey,WordList.Fold.run_encode _ _ _ _ _ n]
  · rw [filtered,discardPrefix_pairBits,List.nil_append]
  · intro j
    exact (prefix_bound ((l.map c).take j) (l.map p) []).trans
      (Nat.add_le_add_left (WordList.length_encode_take (l.map c) j) _)
  · simp only [n,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
      length_pack,List.length_nil]
    omega

variable [LinearOrder V] [Fintype V]

theorem filter_univ (s : Finset V) :
    (Finset.univ : Finset V).sort.filter (fun v => decide (v ∈ s)) = s.sort := by
  let l := (Finset.univ : Finset V).sort.filter (fun v => decide (v ∈ s))
  have eq : l.toFinset = s := by ext v; simp [l]
  have sorted : l.SortedLT :=
    ((Finset.sortedLT_sort (Finset.univ : Finset V)).pairwise.filter _).sortedLT
  exact sorted.sort_toFinset.symm.trans (congrArg (fun t : Finset V => t.sort) eq)

theorem recover_eq (s : Finset V) :
    recover (setKey c Finset.univ) (mask s) = setKey c s := by
  rw [setKey,mask,recover_list,filter_univ,setKey]

end Polylog.Exact.TrackBits
