import Polylog.ListPass

/-! A code only needs to be prescribed on the image of an injection.
Using a disjoint tag for unused variables gives a globally injective
code. Neither an inverse nor a decision procedure for the image runs
on the machine. -/
namespace Polylog.Exact.Tag
open UnitBox (Word)
variable {A B : Type} (f : A → B) (label : A → Word) (spare : B → Word)

noncomputable def extend (b : B) : Word := by
  classical
  exact if h : ∃ a, f a = b then false :: label (Classical.choose h) else true :: spare b

theorem on_image (hf : Function.Injective f) (a : A) :
    extend f label spare (f a) = false :: label a := by
  have h : ∃ x, f x = f a := ⟨a,rfl⟩
  rw [extend,dite_eq_left h,hf (Classical.choose_spec h)]

theorem injective (hl : Function.Injective label) (hs : Function.Injective spare) :
    Function.Injective (extend f label spare) := by
  intro u v eq
  unfold extend at eq
  split at eq <;> split at eq
  · rename_i hu hv
    have e := hl (List.cons.inj eq).2
    exact (Classical.choose_spec hu).symm.trans ((congrArg f e).trans (Classical.choose_spec hv))
  · simp at eq
  · simp at eq
  · exact hs (List.cons.inj eq).2

def separate (a : A → Word) (b : B → Word) : A ⊕ B → Word
  | .inl x => false :: a x
  | .inr y => true :: b y

theorem separate_injective {a : A → Word} {b : B → Word}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (separate a b) := by
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (ha (List.cons.inj eq).2)
  · simp [separate] at eq
  · simp [separate] at eq
  · exact congrArg Sum.inr (hb (List.cons.inj eq).2)

end Polylog.Exact.Tag
