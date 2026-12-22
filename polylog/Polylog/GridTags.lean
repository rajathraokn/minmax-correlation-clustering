import Polylog.TagExtension

/-! Give a fresh variable the identifier of its active coordinate.
Repeated occurrences keep the same identifier. This works even for
orders with duplicates and it never calls idxOf on the machine. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

variable {V I : Type}

theorem slot_parts {i j a b : ℕ} (h : slot i a = slot j b) : i = j ∧ a = b := by
  have p := congrArg Nat.unpair (Nat.add_right_cancel (show Nat.pair i a + 2 = Nat.pair j b + 2 from h))
  simpa only [Nat.unpair_pair,Prod.mk.injEq] using p

theorem move_injective (i : ℕ) :
    Function.Injective (Var.move (V := V) (slot i)) := by
  rintro (a|⟨a,u,v⟩) (b|⟨b,w,z⟩) eq
  · exact congrArg Var.mass (slot_parts (Var.mass.inj eq)).2
  · cases eq
  · cases eq
  · obtain ⟨h,rfl,rfl⟩ := Var.entry.inj eq
    rw [(slot_parts h).2]

theorem disjoint (x : Var V) (n : ℕ) :
    x.move (slot 0) ≠ Var.mass (slot 1 n) := by
  cases x with
  | entry => intro h; cases h
  | mass => exact fun h => Nat.zero_ne_one (slot_parts (Var.mass.inj h)).1

variable [DecidableEq I] (D : Model V I)
abbrev Active := {i : I // i ∈ D.order}

def location : Var V ⊕ Active D → Var V
  | .inl x => x.move (slot 0)
  | .inr i => .mass (slot 1 (D.order.idxOf i.val))

theorem location_inj : Function.Injective (location D) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (move_injective 0 h)
  · exact (disjoint a _ h).elim
  · exact (disjoint b _ h.symm).elim
  · have eq := (slot_parts (Var.mass.inj h)).2
    have e : D.order[D.order.idxOf a.val]? = some a.val := List.getElem?_idxOf a.property
    rw [eq,List.getElem?_idxOf b.property] at e
    exact congrArg Sum.inr (Subtype.ext (Option.some.inj e.symm))

variable (k : Var V → Word) (d : I → Word)

noncomputable def tag := Tag.extend (location D)
  (Tag.separate k (fun i : Active D => d i.val)) k

theorem tag_inj (hk : Function.Injective k) (hd : Function.Injective d) :
    Function.Injective (tag D k d) :=
  Tag.injective _ _ _ (Tag.separate_injective hk (fun _ _ h => Subtype.ext (hd h))) hk

theorem lifted (x : Var V) : tag D k d (x.move (slot 0)) = false :: false :: k x :=
  Tag.on_image (location D) (Tag.separate k (fun i : Active D => d i.val)) k
    (location_inj D) (Sum.inl x)

theorem epigraph (i : I) (h : i ∈ D.order) :
    tag D k d (.mass (slot 1 (D.order.idxOf i))) = false :: true :: d i :=
  Tag.on_image (location D) (Tag.separate k (fun i : Active D => d i.val)) k
    (location_inj D) (Sum.inr ⟨i,h⟩)

end Polylog.Exact.Compile
