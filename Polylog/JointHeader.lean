import Polylog.JointCap

/-! Compile the shared part once per LP. Its old domain and metric can be reused across a sweep. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

noncomputable def headerRows (env saved : Word) :=
  let all := vertices (items env)
  let t := items saved
  let e := context saved
  let rest := accum saved
  collect unitCell [] (cross all all) ++ collect payLine env (accum env) ++
    fees all t e (discardPrefix rest) ++ ceilingRow t (extractPrefix rest) e

noncomputable def headerRows_machine {f g : Word → Word}
    (env : PolyComputes f) (saved : PolyComputes g) :
    PolyComputes (fun x => headerRows (f x) (g x)) :=
  let all := after (after env items_computes) vertices_machine
  let t := after saved items_computes
  let e := after saved context_computes
  let rest := after saved accum_computes
  let box := collect_machine unitCell_machine (const_computes []) (cross_machine all all)
  let pay := collect_machine payLine_machine env (after env accum_computes)
  let old := fees_machine all t e (second rest)
  ((box.append pay).append old).append (ceilingRow_machine t (first rest) e)

variable {V J : Type} [LinearOrder V] [Fintype V] (c : V → Word) (A : Form V J)
    [DecidableRel A.G.hard] (Y : Finset V)

def frozen := pack (setKey c A.T) (BinaryRational.encode A.E)
  (pairBits (BinaryRational.encode A.b,metric A.d))

theorem headerRows_eq (hc : Function.Injective c) (full : A.G.verts = Finset.univ) :
    headerRows (environment c A Y) (frozen c A) = rows (varKey c) (header A Y) := by
  have box := span2 c (f := unitCell) (ctx := []) Finset.univ Finset.univ
    (fun u v => leRow (Aff.lit 0) (Aff.entry 0 u v) ++ leRow (Aff.entry 0 u v) (Aff.lit 1))
    (unitCell_eq c)
  have pay := payment_eq c A Y hc full
  unfold environment at pay
  simp only [headerRows,environment,frozen,items_pack,context_pack,accum_pack,
    extractPrefix_pairBits,discardPrefix_pairBits,vertices_eq,full,box,pay,fees_eq c A hc,
    ceilingRow_eq c A,append_rows,header]

end Polylog.Exact.JointBits
