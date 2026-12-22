import Polylog.GraphRows

/-! Add a family of sparse affine forms in one pass over their
constants and one concatenation of their term lists. There is no
fold of successively larger encoded affine forms. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Fund.Packed

noncomputable def sumRows (w : Word) :=
  pairBits (ShortFold.run Join.snoc (walk SparseBits.name [] w),
    Numeric.sumWords (walk (discardPrefix ∘ discardPrefix) [] w))

noncomputable def sumRows_machine : PolyComputes sumRows :=
  let names := walk_machine SparseBits.name_machine (const_computes []) id_computes
  let values := walk_machine (discardPrefix_computes.comp discardPrefix_computes)
    (const_computes []) id_computes
  (after names (ShortFold.machine Join.snoc_machine)).pair (after values Numeric.sum_machine)

variable {V : Type} (k : Var V → Word)

theorem collected (g : V → Aff V) (l : List V) :
    Aff.collect g l =
      Aff.mk (l.map fun i => (g i).constant).sum (l.flatMap fun i => (g i).terms) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [Aff.collect,ih,Aff.add,List.map_cons,List.sum_cons,List.flatMap_cons]

theorem sumRows_eq (g : V → Aff V) (l : List V) :
    sumRows (WordList.encode (l.map fun v => row k (g v))) = row k (Aff.collect g l) := by
  have t := Join.eq (l.map fun v => (g v).terms.map (term k))
  have a := Numeric.sum_correct (l.map fun v => (g v).constant)
  simp only [List.map_map,Function.comp_def] at t
  simp only [Numeric.scalars,List.map_map,Function.comp_def,rational_eq] at a
  simp only [sumRows,walk,SparseBits.name,WordList.mapWith_encode,Function.comp_def,List.map_map,
    row,terms,discardPrefix_pairBits,extractPrefix_pairBits,t,a,collected]
  rw [List.map_flatMap,List.flatMap_def]

noncomputable def total (f : Word → Word) (ctx w : Word) :=
  sumRows (walk f ctx w)

noncomputable def total_machine {f a b : Word → Word} (m : PolyComputes f)
    (u : PolyComputes a) (v : PolyComputes b) :
    PolyComputes (fun x => total f (a x) (b x)) :=
  after (walk_machine m u v) sumRows_machine

theorem total_eq [LinearOrder V] {f : Word → Word} {ctx : Word}
    (vs : Finset V) (src : V → Word) (out : V → Aff V)
    (ok : ∀ i ∈ vs, f (pairBits (ctx,src i)) = row k (out i)) :
    total f ctx (WordList.encode (vs.sort.map src)) = row k (Aff.total vs out) := by
  rw [total,walk_eq (vs.sort (· ≤ ·)) src (fun i => row k (out i))
    (fun i hi => ok i ((Finset.mem_sort ..).mp hi)),sumRows_eq,Aff.total]

end Polylog.Exact.Compile
