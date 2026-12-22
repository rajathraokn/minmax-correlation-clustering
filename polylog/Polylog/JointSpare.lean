import Polylog.JointObserve

/-! All inactive indices refer to the same unused slot, exactly one past the list. Its tag is disjoint from every lifted variable and every active slack. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

variable {V I : Type} [DecidableEq I] (D : Model V I) (k : Var V → Word) (d : I → Word)

theorem unused :
    ¬ ∃ x, location D x = Var.mass (slot 1 D.order.length) := by
  rintro ⟨x|x,h⟩
  · exact disjoint x _ h
  · have e := (slot_parts (Var.mass.inj h)).2
    exact (List.idxOf_lt_length_iff.mpr x.property).ne e

theorem unused_key :
    tag D k d (.mass (slot 1 D.order.length)) =
      true :: k (.mass (slot 1 D.order.length)) := by
  rw [tag,Tag.extend,dite_eq_right (unused D)]

theorem missing_eq (i : I) (hi : i ∉ D.order) :
    variableRow (true :: k (.mass (slot 1 D.order.length))) = row (tag D k d) (D.q i) := by
  rw [Model.q,List.idxOf_eq_length hi,← unused_key D k d]
  rfl

variable {A : Type} (a : A → Word)

theorem absent_key (ha : Function.Injective a) (l : List A) (i : A) :
    Agree.absent (pairBits (a i,listKey a l)) = true ↔ i ∉ l := by
  rw [listKey,Agree.absent_eq,decide_eq_true_eq]
  apply not_congr
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    exact ha e ▸ hj
  · exact fun h => List.mem_map.mpr ⟨i,h,rfl⟩

noncomputable def lastSlot (w : Word) :=
  address (Nat.bits 1) (UnaryResources.lengthBits (Unary.count w))

noncomputable def lastSlot_machine : PolyComputes lastSlot :=
  address_machine (const_computes (Nat.bits 1)) (after Unary.count_machine UnaryResources.lengthBits_computes)

theorem lastSlot_eq (l : List A) :
    lastSlot (listKey a l) = (slot 1 l.length).bits := by
  rw [lastSlot,listKey,Unary.count_eq,UnaryResources.lengthBits_eq,List.length_replicate,
    List.length_map,address_eq]

end Polylog.Exact.JointBits
