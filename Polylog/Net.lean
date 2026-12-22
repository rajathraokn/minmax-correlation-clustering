import Polylog.Transfer

/-! A retained system has one mutable head domain and a static
forest of retained queries. Enlargement replaces the head domain.
A block's internal domain freezes when the block is transferred. -/
namespace Polylog.Shared
variable {V : Type}

inductive Net (V : Type)
  | empty
  | join (old : Net V) (q : Query V) (onSet : Finset V) (child : Net V)

namespace Net

def size : Net V → ℕ
  | .empty => 0
  | .join old _ _ child => old.size + child.size + 1

variable (G : Graph V) (B : ℚ)

def model (Y : Finset V) : Net V → System V
  | .empty => Basic G B Y
  | .join old q Z child => fun h d =>
      model Y old h d ∧ retain q (model Z child) h d

variable {G B} {Y Z : Finset V} {T : Net V} {m : ℚ} {x : Matrix V}

theorem head (p : T.model G B Y m x) : Basic G B Y m x := by
  induction T with
  | empty => exact p
  | join old q Z child ih _ => exact ih p.1

theorem resize (sub : Y ⊆ Z) :
    T.model G B Z m x ↔ Basic G B Z m x ∧ T.model G B Y m x := by
  induction T with
  | empty =>
    exact ⟨fun h => ⟨h,h.restrict sub⟩,And.left⟩
  | join old q W child ih _ =>
    simp only [model,ih,and_assoc]

/-- Strengthening only the active head keeps all old query tests. -/
theorem merge {q : Query V} {K : Net V} (old : T.model G B Y m x)
    (block : retain q (K.model G B Z) m x) :
    (join T q Z K).model G B Y m x := ⟨old,block⟩

end Net

theorem Built.net {G : Graph V} {B : ℚ} {Y : Finset V} {K : System V} {n : ℕ}
    (h : Built G B Y K n) : ∃ T : Net V, T.size = n ∧ T.model G B Y = K := by
  induction h with
  | start Y => exact ⟨.empty,rfl,rfl⟩
  | grow sub old ih =>
    obtain ⟨T,eq,rfl⟩ := ih
    refine ⟨T,eq,?_⟩
    funext m x
    exact propext (Net.resize sub)
  | @add Y Z K L n k sub q left right old child ih ic =>
    obtain ⟨T,eq,rfl⟩ := ih
    obtain ⟨U,eu,rfl⟩ := ic
    exact ⟨.join T q Z U,by rw [Net.size,eq,eu],rfl⟩

end Polylog.Shared
