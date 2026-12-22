import Polylog.SlotMove

/-! Projects the coordinates in domain, query, domain order. Every
target belongs to the enumeration, so the inactive branch of the
semantic expression is never used. The order may contain repeats. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net)

noncomputable def target (x : Word) :=
  let ids := extractPrefix x
  let p := discardPrefix x
  let u := extractPrefix p
  let rest := discardPrefix p
  let i := index (extractPrefix rest) ids
  pairBits (p,entry (address i (Nat.bits 0)) (pairBits (u,discardPrefix rest)))

noncomputable def target_machine : PolyComputes target :=
  let p := discardPrefix_computes
  let r := second p
  let i := index_machine (first r) extractPrefix_computes
  let k := address_machine i (const_computes (Nat.bits 0))
  p.pair (entry_machine k ((first p).pair (second r)))

noncomputable def requests (y ids : Word) :=
  walk target ids (cross y (cross ids y))

noncomputable def requests_machine {u v : Word → Word} (a : PolyComputes u) (b : PolyComputes v) :
    PolyComputes (fun x => requests (u x) (v x)) :=
  walk_machine target_machine b (cross_machine a (cross_machine b a))

variable {V J : Type} [LinearOrder V] [Fintype V] [DecidableEq J]
    (c : V → Word) (d : J → Word) (hd : Function.Injective d)
    (A : Form V J) (Y : Finset V) (order : List ↥A.I) (T : ↥A.I → Net V)
include hd

theorem target_eq (u v : V) (i : ↥A.I) (h : i ∈ order) :
    target (pairBits (listKey d (order.map Subtype.val),
      duo c (duo d c) (u,i.val,v))) =
      record (manyModel A Y order T) (varKey c) (duo c (duo d c)) (u,i.val,v) := by
  have inj : Function.Injective (fun i : ↥A.I => d i.val) := hd.comp Subtype.val_injective
  have j := index_eq _ inj h
  have ids : listKey d (order.map Subtype.val) = listKey (fun i => d i.val) order := by
    rw [listKey,listKey,List.map_map]
    rfl
  simp only [target,ids,duo,extractPrefix_pairBits,discardPrefix_pairBits,j,address_eq,entry_eq c,
    record,manyModel,dite_eq_left i.property]

theorem requests_eq :
    requests (setKey c Y) (listKey d (order.map Subtype.val)) =
    WordList.encode ((manyModel A Y order T).order.map
      (record (manyModel A Y order T) (varKey c) (duo c (duo d c)))) := by
  rw [requests,setKey,cross_eq,cross_eq]
  refine walk_eq (Y.sort.product ((order.map Subtype.val).product Y.sort)) (duo c (duo d c))
    (record (manyModel A Y order T) (varKey c) (duo c (duo d c))) ?_
  rintro ⟨u,i,v⟩ h
  obtain ⟨_,m,_⟩ := (show u ∈ Y.sort ∧ i ∈ order.map Subtype.val ∧ v ∈ Y.sort from
    ⟨(List.mem_product.mp h).1,List.mem_product.mp (List.mem_product.mp h).2⟩)
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
  exact target_eq c d hd A Y order T u v t ht

end Polylog.Exact.JointBits
