import Polylog.JointLink

/-! Compile each retained system locally before changing its addresses. The normalization, two means and pointwise bound refer only to its root. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

noncomputable def component (env e k q w : Word) :=
  let g := items env
  let j := address k (Nat.bits 0)
  let a := extractPrefix q
  let b := discardPrefix q
  walk shiftRow k (emitMany g (context env) w) ++ equal (Compile.mass j) oneRow ++
    atMost (literal (BinaryRational.encode (9/10))) (average j a b) ++
    atMost (insideCost j a b) (literal (BinaryRational.encode (1/100))) ++
    compareRows (vertices g) j e

noncomputable def component_machine {f g h u v : Word → Word}
    (env : PolyComputes f) (e : PolyComputes g) (k : PolyComputes h)
    (q : PolyComputes u) (w : PolyComputes v) :
    PolyComputes (fun x => component (f x) (g x) (h x) (u x) (v x)) :=
  let graphWord := after env items_computes
  let j := address_machine k (const_computes (Nat.bits 0))
  let a := first q
  let b := second q
  let retained := walk_machine shiftRow_machine k
    (emitMany_machine graphWord (after env context_computes) w)
  let massOne := equal_machine (mass_machine j) (const_computes oneRow)
  let sep := atMost_machine (const_computes (literal (BinaryRational.encode (9/10))))
    (average_machine j a b)
  let tight := atMost_machine (insideCost_machine j a b)
    (const_computes (literal (BinaryRational.encode (1/100))))
  (((retained.append massOne).append sep).append tight).append
    (compareRows_machine (after graphWord vertices_machine) j e)

variable {V J : Type} [LinearOrder V] [Fintype V] (c : V → Word) (A : Form V J)
    [DecidableRel A.G.hard] (Y : Finset V)

def question (q : Query V) := pairBits (setKey c q.A,setKey c q.D)

theorem component_eq (hc : Function.Injective c) (full : A.G.verts = Finset.univ)
    (i : ↥A.I) (k : ℕ) (L : List (Shared.Clause V)) :
    component (environment c A Y) (BinaryRational.encode A.E) k.bits (question c (A.Q i))
      (listKey (clause c) L) = rows (varKey c) (part A i k L) := by
  simp only [component,environment,question,items_pack,context_pack,
    extractPrefix_pairBits,discardPrefix_pairBits,emitMany_eq c A.G hc full,shiftRows_eq,
    address_eq,mass_eq c,oneRow,literal_eq (varKey c),equal_eq,average_eq,
    insideCost_eq c _ (A.Q i),atMost_eq,vertices_eq,full,compareRows_eq,append_rows,part]

end Polylog.Exact.JointBits
