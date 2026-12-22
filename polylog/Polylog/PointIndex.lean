import Polylog.JointOrder

/-! Locate a stored matrix entry using only its two vertex names.
The array itself already has the order used in the event tape. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

noncomputable def readPair (ids data xy : Word) :=
  WordList.Lookup.run (pairBits (index xy ids,data))

noncomputable def readPair_machine {a b e : Word → Word}
    (names : PolyComputes a) (arr : PolyComputes b) (xy : PolyComputes e) :
    PolyComputes (fun x => readPair (a x) (b x) (e x)) :=
  let v := after ((index_machine xy names).pair arr) WordList.Lookup.run_computes
  v

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)

def metric (d : V → V → ℚ) :=
  Fund.Packed.arrayWord (Fund.Packed.point (fun a : V × V => d a.1 a.2)).data

theorem point_eq (hc : Function.Injective c) (p : Fund.Packed.Point V) (x : V × V) :
    readPair (listKey (duo c c) (Fund.Packed.pairs V))
      (Fund.Packed.arrayWord p.data) (duo c c x) = BinaryRational.encode (p.read x) := by
  rw [readPair,index_eq (duo c c) (duo_injection hc hc) (Fund.Packed.covers x)]
  exact Fund.Packed.point_lookup p x

theorem metric_eq (hc : Function.Injective c) (d : V → V → ℚ) (u v : V) :
    readPair (cross (setKey c Finset.univ) (setKey c Finset.univ)) (metric d)
      (pairBits (c u,c v)) = BinaryRational.encode (d u v) := by
  have t := point_eq c hc (Fund.Packed.point (fun a : V × V => d a.1 a.2)) (u,v)
  rw [Fund.Packed.point_read] at t
  rw [setKey,cross_eq]
  exact t

end Polylog.Exact.JointBits
