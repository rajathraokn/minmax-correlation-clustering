import Polylog.MetricMask

/-! Compile both inequalities for each old ordered pair. This group
of rows is constant through a sweep of growing domains. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

noncomputable def feeCell (x : Word) :=
  let env := extractPrefix x
  let p := discardPrefix x
  let d := readPair (items env) (accum env) p
  let y := entry (Nat.bits 1) p
  atMost zeroRow y ++ atMost (excessRow (context env) d p) y

noncomputable def feeCell_machine : PolyComputes feeCell :=
  let env := extractPrefix_computes
  let p := discardPrefix_computes
  let d := readPair_machine (after env items_computes) (after env accum_computes) p
  let y := entry_machine (const_computes (Nat.bits 1)) p
  let cost := excessRow_machine (after env context_computes) d p
  (atMost_machine (const_computes zeroRow) y).append (atMost_machine cost y)

noncomputable def fees (all t e d : Word) :=
  collect feeCell (pack (cross all all) e d) (cross t t)

noncomputable def fees_machine {a b k h : Word → Word} (all : PolyComputes a)
    (t : PolyComputes b) (e : PolyComputes k) (d : PolyComputes h) :
    PolyComputes (fun x => fees (a x) (b x) (k x) (h x)) :=
  collect_machine feeCell_machine (pack_computes (cross_machine all all) e d) (cross_machine t t)

variable {V J : Type} [LinearOrder V] [Fintype V] (c : V → Word) (A : Form V J)
    (hc : Function.Injective c)
include hc

theorem feeCell_eq (u v : V) :
    feeCell (pairBits (pack (cross (setKey c Finset.univ) (setKey c Finset.univ))
      (BinaryRational.encode A.E) (metric A.d),pairBits (c u,c v))) =
      rows (varKey c) (costRows A u v) := by
  simp only [feeCell,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,metric_eq c hc,excessRow_eq c A,entry_eq c,zeroRow,literal_eq (varKey c),
    atMost_eq,append_rows,costRows]

theorem fees_eq :
    fees (setKey c Finset.univ) (setKey c A.T) (BinaryRational.encode A.E) (metric A.d) =
      rows (varKey c) (each A.T fun u => each A.T (costRows A u)) :=
  span2 c (f := feeCell) (ctx := pack (cross (setKey c Finset.univ) (setKey c Finset.univ))
    (BinaryRational.encode A.E) (metric A.d)) A.T A.T (costRows A) (feeCell_eq c A hc)

end Polylog.Exact.JointBits
