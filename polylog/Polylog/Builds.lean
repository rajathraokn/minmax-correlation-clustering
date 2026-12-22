import Polylog.SeedSize

/-! Composition on meaningful inputs. The input type can include
dimensions, vertex types and ordering proofs. Every reduction has
one fixed word machine and polynomial, chosen before those inputs. -/
namespace Polylog.Exact
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)

def Builds {X : Type*} (s t : X → Word) : Prop :=
  ∃ g : Word → Word, Nonempty (PolyComputes g) ∧ ∀ x, g (s x) = t x

namespace Builds
variable {X Y : Type*} {s a b c : X → Word}

theorem apply {g : Word → Word} (h : PolyComputes g) (eq : ∀ x, g (s x) = a x) :
    Builds s a := ⟨g,⟨h⟩,eq⟩

theorem self (s : X → Word) : Builds s s := apply id_computes (fun _ => rfl)
theorem const (s : X → Word) (w : Word) : Builds s (fun _ => w) :=
  apply (const_computes w) (fun _ => rfl)

theorem pull (h : Builds s a) (e : Y → X) : Builds (s ∘ e) (a ∘ e) := by
  obtain ⟨g,hg,eq⟩ := h
  exact ⟨g,hg,fun y => eq (e y)⟩

theorem change (h : Builds s a) (eq : ∀ x, a x = b x) : Builds s b :=
  (funext eq : a = b) ▸ h

theorem next (h : Builds s a) {f : Word → Word} (hf : PolyComputes f)
    (out : ∀ x, f (a x) = b x) : Builds s b := by
  obtain ⟨g,⟨hg⟩,eq⟩ := h
  exact apply (hg.comp hf) (fun x => by rw [Function.comp_apply,eq,out])

theorem trans (h : Builds s a) (k : Builds a b) : Builds s b := by
  obtain ⟨_,⟨hf⟩,eq⟩ := k
  exact h.next hf eq

theorem pair (h : Builds s a) (k : Builds s b) :
    Builds s (fun x => pairBits (a x,b x)) := by
  obtain ⟨_,⟨hg⟩,eq⟩ := h
  obtain ⟨_,⟨hf⟩,eq'⟩ := k
  exact apply (hg.pair hf) (fun x => by rw [eq,eq'])

theorem fst (h : Builds s (fun x => pairBits (a x,b x))) : Builds s a :=
  h.next extractPrefix_computes (fun _ => extractPrefix_pairBits ..)

theorem snd (h : Builds s (fun x => pairBits (a x,b x))) : Builds s b :=
  h.next discardPrefix_computes (fun _ => discardPrefix_pairBits ..)

theorem pack (h : Builds s a) (k : Builds s b) (l : Builds s c) :
    Builds s (fun x => WordList.Fold.pack (a x) (b x) (c x)) :=
  h.pair (k.pair l)

theorem append (h : Builds s a) (k : Builds s b) :
    Builds s (fun x => a x ++ b x) := by
  obtain ⟨_,⟨hg⟩,eq⟩ := h
  obtain ⟨_,⟨hf⟩,eq'⟩ := k
  exact apply (hg.append hf) (fun x => by rw [eq,eq'])

theorem cons (h : Builds s a) (k : Builds s b) :
    Builds s (fun x => WordList.cons (a x) (b x)) := by
  obtain ⟨_,⟨hg⟩,eq⟩ := h
  obtain ⟨_,⟨hf⟩,eq'⟩ := k
  exact apply (WordList.cons_computes hg hf) (fun x => by rw [eq,eq'])

theorem toTM {A B : Type} {f : A → B} {u : A → Word} {v : B → Word}
    (h : Builds u (v ∘ f)) : Nonempty (Turing.TM2ComputableInPolyTime u v f) := by
  obtain ⟨_,⟨hg⟩,eq⟩ := h
  exact ⟨hg.reencode _ _ eq⟩

end Builds
end Polylog.Exact
