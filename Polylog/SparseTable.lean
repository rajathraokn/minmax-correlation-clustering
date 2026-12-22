import Polylog.SparseCoeff

namespace Polylog.Exact.SparseBits
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
attribute [local irreducible] WordList.mapWith WordList.Fold.run
open Polylog.Exact.Dense

noncomputable def line (x : Word) :=
  pairBits (expand x,BinaryRational.negWords (discardPrefix (discardPrefix x)))

noncomputable def line_machine : PolyComputes line :=
  expand_machine.pair
    ((discardPrefix_computes.comp discardPrefix_computes).comp BinaryRational.negWords_computes)

noncomputable def prepare (x : Word) :=
  pairBits (WordList.mapWith line (pairBits (identifiers (retain x),retain x)),
    expand (pairBits (identifiers (retain x),discardPrefix x)))

/-- Keep the output in applied form when combining the three passes. -/
noncomputable def after {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => g (f x)) := a.comp b

noncomputable def prepare_machine : PolyComputes prepare :=
  let ids := after retain_machine identifiers_machine
  (after (ids.pair retain_machine) (WordList.mapWith_computes line_machine)).pair
    (after (ids.pair discardPrefix_computes) expand_machine)

variable (p : Instance)
abbrev vars := keys (p.D.dataRows p.m)

theorem in_order (f : Var p.V → Word) :
    series p.e (fun j => f j.val) = WordList.encode ((vars p).map f) := by
  rw [Instance.e,Model.colEnum,series_eq,orderKeys,List.map_map]
  exact congrArg WordList.encode (List.attach_map_val (f := f))

noncomputable def entries (r : Aff p.V) := vector p.e (fun j => coefficient j.val r.terms)
noncomputable def fullRow (r : Aff p.V) := pairBits (entries p r,BinaryRational.encode (-r.constant))

theorem data_eq : p.data = pairBits
    (WordList.encode ((p.D.dataRows p.m).map (fullRow p)),entries p p.D.price) := by
  have h := List.map_ofFn (g := fullRow p) (f := (p.D.dataRows p.m).get)
  rw [List.ofFn_get] at h
  rw [h]
  rfl

variable (k : Var p.V → Word) (inj : Function.Injective k)
def input := code k (p.D.build p.m) p.D.price

include inj

theorem price_eq (r : Aff p.V) :
    expand (pairBits (WordList.encode ((vars p).map k),row k r)) = entries p r := by
  rw [expand_eq k inj]
  exact (in_order p (fun v => BinaryRational.encode (coefficient v r.terms))).symm

theorem line_eq (r : Aff p.V) :
    line (pairBits (WordList.encode ((vars p).map k),row k r)) = fullRow p r := by
  rw [line,price_eq p k inj,fullRow,discardPrefix_pairBits,row,discardPrefix_pairBits,
    BinaryRational.negWords_encode]

theorem prepare_eq : prepare (input p k) = p.data := by
  have t : retain (input p k) = rows k (p.D.dataRows p.m) := retain_eq ..
  have pr : discardPrefix (input p k) = row k p.D.price := discardPrefix_pairBits ..
  rw [prepare,t,identifiers_eq k inj,pr,price_eq p k inj,data_eq]
  rw [rows,WordList.mapWith_encode,List.map_map]
  exact congrArg (fun l => pairBits (WordList.encode l,entries p p.D.price))
    (congrArg (fun f => (p.D.dataRows p.m).map f) (funext (line_eq p k inj)))

end Polylog.Exact.SparseBits
