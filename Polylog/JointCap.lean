import Polylog.JointBudget

/-! Sum the excess variables directly. No cardinality division is needed for an empty old domain. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

def cap (b e : Word) := scale (1/100) (mul (mul b b) e)

noncomputable def cap_machine {f g : Word → Word} (b : PolyComputes f) (e : PolyComputes g) :
    PolyComputes (fun x => cap (f x) (g x)) :=
  scale_machine (1/100) (mul_machine (mul_machine b b) e)

theorem cap_eq (b e : ℚ) :
    cap (BinaryRational.encode b) (BinaryRational.encode e) =
      BinaryRational.encode (b^2*e/100) := by
  rw [cap,mul_eq,mul_eq,scale_eq]
  congr 1
  ring

noncomputable def ceilingRow (t b e : Word) :=
  atMost (Compile.total meanLine (pairBits (Nat.bits 1,t)) t) (literal (cap b e))

noncomputable def ceilingRow_machine {f g h : Word → Word}
    (t : PolyComputes f) (b : PolyComputes g) (e : PolyComputes h) :
    PolyComputes (fun x => ceilingRow (f x) (g x) (h x)) :=
  let ctx := (const_computes (Nat.bits 1)).pair t
  atMost_machine (total_machine meanLine_machine ctx t) (literal_machine (cap_machine b e))

variable {V J : Type} [LinearOrder V] (c : V → Word) (A : Form V J)

theorem ceilingRow_eq :
    ceilingRow (setKey c A.T) (BinaryRational.encode A.b) (BinaryRational.encode A.E) =
      rows (varKey c) (leRow (Aff.total A.T fun u => Aff.total A.T fun v => Aff.entry 1 u v)
        (Aff.lit (A.b^2 * A.E / 100))) := by
  have t := total_eq (varKey c) (f := meanLine) (ctx := pairBits (Nat.bits 1,setKey c A.T))
    A.T c (fun u => Aff.total A.T fun v => Aff.entry 1 u v)
    (fun u _ => meanLine_eq c 1 A.T u)
  have h : setKey c A.T = WordList.encode (A.T.sort.map c) := rfl
  rw [ceilingRow,cap_eq,literal_eq (varKey c),h]
  rw [h] at t
  rw [t,atMost_eq]

end Polylog.Exact.JointBits
