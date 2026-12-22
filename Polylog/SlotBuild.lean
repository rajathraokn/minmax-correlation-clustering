import Polylog.FixedRows

namespace Polylog.Exact.Dense.Instance
open Shared.LP Faces Votes
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
variable (p : Instance)

noncomputable def onLine (t : Bool) (i : p.F) :=
  intLine p.e (fun j => (p.scale:ℤ)*signed t (p.P.left i j)) (signed t (p.P.right i))

noncomputable def slot (t : Bool) (i : p.F) :=
  WordList.Fold.pack (p.position i).bits (p.onLine t i) (intLine p.e (fun _ => 0) 0)

theorem slot_build (t : Bool) : Builds integralData (fun p => series p.f (p.slot t)) := by
  refine tagged_flags.visit readScale ?_
  let k := fun q : Sigma F => q.1.scale.bits
  let key := fun q : Sigma F => (q.1.position q.2).bits
  let row := fun q : Sigma F => intLine q.1.e (q.1.P.left q.2) (q.1.P.right q.2)
  let tag := fun q => pairBits (key q,row q)
  have item := Builds.right k tag
  have a := item.fst (a := key) (b := row)
  have r := item.snd (a := key) (b := row)
  exact a.pack ((r.flip t).rescale (Builds.left k tag)) r.off

theorem slot_eq (t : Bool) (i : p.F) :
    cell (p.P.slot p.P.peak (orderKeys (p.D.dataRows p.m)) (p.D.flags p.m) (t,i)) =
      p.slot t i := by
  have row (s : Finset p.F) :
      (p.P.fixed p.P.peak s 0).A (.inr (.inl (t,i))) =
        fun j => (p.scale:ℤ)*signed t (if i ∈ s then p.P.left i j else 0) := by
    funext j
    cases t <;> rfl
  have rhs (s : Finset p.F) :
      (p.P.fixed p.P.peak s 0).rhs (.inr (.inl (t,i))) =
        signed t (if i ∈ s then p.P.right i else 0) := by
    cases t <;> rfl
  simp only [cell,Program.slot,line_eq,slot,onLine,row,rhs,Finset.mem_singleton_self,
    Finset.notMem_empty,ite_true,ite_false]
  have z : signed t 0 = 0 := by cases t <;> simp [signed]
  simp only [z,mul_zero]
  rfl

theorem list_eq :
    cells (p.D.plan p.m).rows = series p.f (p.slot false) ++ series p.f (p.slot true) := by
  rw [series_flags,series_flags,← WordList.encode_append]
  change cells (([false,true] ×ˢ (p.D.flags p.m)).map
    (p.P.slot p.P.peak (orderKeys (p.D.dataRows p.m)) (p.D.flags p.m))) = _
  simp only [cells,List.product_cons,List.nil_product,List.append_nil,List.map_append,
    List.map_map,Function.comp_def,slot_eq]

theorem cells_build : Builds integralData (fun p => cells (p.D.plan p.m).rows) :=
  ((slot_build false).append (slot_build true)).change (fun p => p.list_eq.symm)

end Polylog.Exact.Dense.Instance
