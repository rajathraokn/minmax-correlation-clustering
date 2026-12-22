import Polylog.GraphBudget

namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold

noncomputable def basicRows (g b i y : Word) :=
  atMost zeroRow (mass i) ++
  collect bounds i (cross (vertices g) (vertices g)) ++
  collect diagonal i y ++
  collect reflect i (cross y y) ++
  collect triangle i (cross y (cross y y)) ++
  collect costLine (pack g b (pairBits (i,y))) y

noncomputable def basicRows_machine {g b i y : Word → Word} (hg : PolyComputes g)
    (hb : PolyComputes b) (hi : PolyComputes i) (hy : PolyComputes y) :
    PolyComputes (fun x => basicRows (g x) (b x) (i x) (y x)) :=
  let v := after hg vertices_machine
  let a := atMost_machine (const_computes zeroRow) (mass_machine hi)
  let box := collect_machine bounds_machine hi (cross_machine v v)
  let d := collect_machine diagonal_machine hi hy
  let s := collect_machine reflect_machine hi (cross_machine hy hy)
  let t := collect_machine triangle_machine hi (cross_machine hy (cross_machine hy hy))
  let p := collect_machine costLine_machine (pack_computes hg hb (hi.pair hy)) hy
  ((((a.append box).append d).append s).append t).append p

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (G : Graph V)
    [DecidableRel G.hard]

theorem basicRows_eq (hc : Function.Injective c) (full : G.verts = Finset.univ)
    (B : ℚ) (i : ℕ) (Y : Finset V) :
    basicRows (graph c G) (BinaryRational.encode B) i.bits (setKey c Y) =
      rows (varKey c) (base G B i Y) := by
  have box := span2 c (f := bounds) (ctx := i.bits) Finset.univ Finset.univ
    (fun u v => leRow (Aff.lit 0) (Aff.entry i u v) ++ leRow (Aff.entry i u v) (Aff.mass i))
    (bounds_eq c i)
  have diag := each_eq (varKey c) (f := diagonal) (ctx := i.bits) Y c
    (fun u => eqRow (Aff.entry i u u) (Aff.lit 0)) (fun u _ => diagonal_eq c i u)
  have s := span2 c (f := reflect) (ctx := i.bits) Y Y
    (fun u v => eqRow (Aff.entry i u v) (Aff.entry i v u)) (reflect_eq c i)
  have t := span3 c (f := triangle) (ctx := i.bits) Y Y Y
    (fun u v w => leRow (Aff.entry i u w) ((Aff.entry i u v).add (Aff.entry i v w)))
    (triangle_eq c i)
  have cost := each_eq (varKey c) (f := costLine)
    (ctx := pack (graph c G) (BinaryRational.encode B) (pairBits (i.bits,setKey c Y))) Y c
    (fun u => leRow (Aff.total Y fun v => Aff.times (G.pos u v) (Aff.entry i u v))
      (Aff.times B (Aff.mass i))) (fun u _ => costLine_eq c G hc full B i Y u)
  rw [basicRows,zeroRow,literal_eq (varKey c),mass_eq c,atMost_eq,vertices_eq,full,box,s,t]
  change collect diagonal i.bits (setKey c Y) = _ at diag
  change collect costLine _ (setKey c Y) = _ at cost
  rw [diag,cost,append_rows,append_rows,append_rows,append_rows,append_rows,base]

end Polylog.Exact.Compile
