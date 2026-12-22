import Polylog.MovementReaders

/-! Use the enumerated anchor pairs and baseline vertices as columns. The emitted vectors are exactly the path of the compacted table. -/
namespace Polylog.Exact.MarkBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Motion
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open TrackBits (restrictVector restrictVector_eq restrictVector_machine number_range)
open WordList.Fold

open Anchor

variable {V : Type} [LinearOrder V] (t : Table V) (F : Scene V)

def columns := ((t.pairOrder F).map Subtype.val).product F.Y₀.sort

theorem columns_nodup : (columns t F).Nodup := by
  have unique : (t.pairOrder F).Nodup := List.nodup_dedup _
  exact List.Nodup.product (unique.map Subtype.val_injective) (Finset.sort_nodup ..)

variable {F} {G : Graph V} {B : ℚ} (p : F.Valid G B)
include p

theorem columns_eq :
    (columns t F).toFinset = t.pairs F ×ˢ F.Y₀ := by
  ext ⟨q,v⟩
  rw [columns,List.mem_toFinset,Finset.mem_product]
  change (q,v) ∈ (t.pairOrder F).map Subtype.val ×ˢ F.Y₀.sort ↔ _
  rw [List.mem_product,Finset.mem_sort]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact i.property
  · intro h
    exact List.mem_map.mpr ⟨⟨q,h⟩,t.covers p _,rfl⟩

variable [Fintype V] (c : V → Word) (hc : Function.Injective c)
include hc

theorem compact_eq :
    let r := jointReader c hc t.path
    let u := t.compact F
    let first := crossing (t.pairs F ×ˢ F.Y₀) t.path (Quota.threshold t.K) t.width t.N
    run (r.input F.Y₀ (columns t F) (Quota.threshold t.K) t.width t.N) =
      pairBits (setKey (fun v => timeWord (first v)) F.Y₀,
        listKey (fun i => arrayWord (Fund.Packed.vector (axes V) (u.path i)).data)
          (List.range (u.N+1))) := by
  have e := run_eq (jointReader c hc t.path) F.Y₀ (columns t F)
    (Quota.threshold t.K) t.width t.N (columns_nodup t F)
  rw [columns_eq t p] at e
  exact e

end Polylog.Exact.MarkBits
