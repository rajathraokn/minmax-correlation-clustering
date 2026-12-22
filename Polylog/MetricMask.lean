import Polylog.PointIndex

/-! Only one bit of the saved metric affects each excess row.
Preserve the boundary d = 2E, including E = 0. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold
open BinaryRational (mulWords mulWords_pair mulWords_computes leWords leWords_pair leWords_computes)

def mul (u v : Word) := mulWords (pairBits (u,v))

noncomputable def mul_machine {u v : Word → Word} (a : PolyComputes u) (b : PolyComputes v) :
    PolyComputes (fun x => mul (u x) (v x)) :=
  let m := after (a.pair b) mulWords_computes
  m

theorem mul_eq (a b : ℚ) :
    mul (BinaryRational.encode a) (BinaryRational.encode b) = BinaryRational.encode (a*b) :=
  mulWords_pair ..

def scale (q : ℚ) (u : Word) := mul (BinaryRational.encode q) u

noncomputable def scale_machine (q : ℚ) {u : Word → Word} (a : PolyComputes u) :
    PolyComputes (fun x => scale q (u x)) := mul_machine (const_computes _) a

theorem scale_eq (a b : ℚ) :
    scale a (BinaryRational.encode b) = BinaryRational.encode (a*b) :=
  mul_eq ..

def active (e d : Word) := (leWords (pairBits (d,scale 2 e))).head?.getD false

noncomputable def active_machine {u v : Word → Word} (a : PolyComputes u) (b : PolyComputes v) :
    PolyComputes (fun x => [active (u x) (v x)]) :=
  let q := after (b.pair (scale_machine 2 a)) leWords_computes
  let m := after q head_computes
  m

theorem active_eq (e d : ℚ) :
    active (BinaryRational.encode e) (BinaryRational.encode d) = decide (d ≤ 2*e) := by
  rw [active,scale_eq,leWords_pair]
  rfl

def excessRow (e d p : Word) :=
  if active e d then minus (entry (Nat.bits 0) p) (literal (scale 3 e)) else zeroRow

noncomputable def excessRow_machine {a b k : Word → Word}
    (e : PolyComputes a) (d : PolyComputes b) (p : PolyComputes k) :
    PolyComputes (fun x => excessRow (a x) (b x) (k x)) :=
  let var := entry_machine (const_computes (Nat.bits 0)) p
  let cost := literal_machine (scale_machine 3 e)
  (active_machine e d).cond (minus_machine var cost) (const_computes zeroRow)

variable {V J : Type} (c : V → Word) (A : Form V J)

theorem excessRow_eq (u v : V) :
    excessRow (BinaryRational.encode A.E) (BinaryRational.encode (A.d u v)) (pairBits (c u,c v)) =
      row (varKey c) (excess A u v) := by
  rw [excessRow,active_eq,excess]
  by_cases h : A.d u v ≤ 2*A.E
  · simp only [h,decide_true,ite_true,entry_eq c,scale_eq,literal_eq (varKey c),minus_eq]
  · simp only [h,decide_false,Bool.false_eq_true,ite_false,zeroRow,literal_eq (varKey c)]

end Polylog.Exact.JointBits
