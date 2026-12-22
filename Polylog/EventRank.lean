import Polylog.EventRead

/-! A retained system is indexed by the route, level, outer epoch and rank of its query in the fixed order. The inner epoch is irrelevant to this lookup. -/
namespace Polylog.Exact.EventBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open FlatNet (chunk fresh resize)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

def group (a : Route) (j r : ℕ) := pack (route a) j.bits r.bits

def address (g slot : Word) :=
  true :: pack (items g) (context g) (pairBits (accum g,slot))

noncomputable def address_machine {f h : Word → Word} (a : PolyComputes f) (b : PolyComputes h) :
    PolyComputes (fun x => address (f x) (h x)) :=
  prepend true (pack_computes (after a items_computes) (after a context_computes)
    ((after a accum_computes).pair b))

theorem address_eq (a : Route) (j r i : ℕ) :
    address (group a j r) i.bits = owner (some (a,j,r,i)) := by
  rw [address,group,items_pack,context_pack,accum_pack]
  rfl

noncomputable def restore (x : Word) :=
  let env := extractPrefix x
  let row := discardPrefix x
  let t := extractPrefix row
  let k := address (items env) (discardPrefix row)
  pack (extractPrefix t) (discardPrefix t) (readLatest (context env) k (accum env))

noncomputable def restore_machine : PolyComputes restore :=
  let env := extractPrefix_computes
  let row := discardPrefix_computes
  let t := first row
  let k := address_machine (after env items_computes) (second row)
  pack_computes (first t) (second t)
    (readLatest_machine (after env context_computes) k (after env accum_computes))

variable {V I : Type} [LinearOrder V] [BEq I] [LawfulBEq I] (c : V → Word) (d : I → Word)
    (q : I → Shared.Query V) (order : List I)

def template (i : I) := pairBits (d i,JointBits.question c (q i))

theorem label_eq (f : I → Word) (unique : order.Nodup) :
    JointBits.numbered (listKey f order) =
      listKey (fun i => pairBits (f i,(order.idxOf i).bits)) order := by
  have pos : List.range order.length = order.map order.idxOf := by
    apply List.ext_getElem
    · simp
    · intro i h _
      rw [List.getElem_range,List.getElem_map,unique.idxOf_getElem]
  rw [JointBits.numbered,listKey,WordList.Indices.run_encode,List.length_map,pos,List.map_map]
  exact TrackBits.zip_same order f (Nat.bits ∘ order.idxOf)

omit [LawfulBEq I] in
theorem restore_eq (a : Route) (j r : ℕ) (Y : Finset V) (l : EventLog V) (i : I) :
    restore (pairBits (pack (group a j r) (setKey c Y) (journal c l),
      pairBits (template c d q i,(order.idxOf i).bits))) =
      pack (d i) (JointBits.question c (q i))
        (chunk c Y (l.latest (some (a,j,r,order.idxOf i)))) := by
  simp only [restore,template,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
    context_pack,accum_pack,address_eq,readLatest_eq]

end Polylog.Exact.EventBits
