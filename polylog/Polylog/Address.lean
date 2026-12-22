import Polylog.Cache

/-! A failed pass consumes one fresh address. Counts apply to the
entire cache, including interrupted and superseded computations. -/
namespace Polylog.Work
open Finset
variable {R : Type} [DecidableEq R]

abbrev Key (R : Type) := R × ℕ × ℕ

def limit (H b M T : ℕ) := (2*M^(b+2))*(H*T)

structure Archive (R : Type) where
  cache : Cache R
  lost : Finset (Key R)

namespace Archive
variable (A : Archive R)

structure Valid (H b M T : ℕ) : Prop where
  cache : A.cache.Valid H b
  root : A.cache.D A.cache.root ≤ M
  entries : ∀ p ∈ A.lost, p.1 ∈ A.cache.seen ∧ p.2.1 < H ∧ p.2.2 < T

variable {A} {H b M T : ℕ}

theorem Valid.bound (h : A.Valid H b M T) : A.lost.card ≤ limit H b M T := by
  have sub : A.lost ⊆ A.cache.seen ×ˢ (range H ×ˢ range T) := by
    intro p hp
    obtain ⟨r,j,k⟩ := h.entries p hp
    exact mem_product.mpr ⟨r,mem_product.mpr ⟨mem_range.mpr j,mem_range.mpr k⟩⟩
  apply (card_le_card sub).trans
  rw [card_product,card_product,card_range,card_range]
  exact Nat.mul_le_mul_right _ (h.cache.bound.trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h.root _)))

/-- It is enough to compare the stamp at a retry with all the
previous failure stamps at the same record and level. -/
def Newer (A : Archive R) (k : Key R) : Prop :=
  ∀ x ∈ A.lost, x.1 = k.1 → x.2.1 = k.2.1 → x.2.2 < k.2.2

omit [DecidableEq R] in
theorem Newer.fresh {k : Key R} (h : A.Newer k) : k ∉ A.lost :=
  fun mem => (lt_irrefl _) (h k mem rfl rfl)

theorem step {A' : Archive R} {k : Key R} (fresh : A.Newer k)
    (keep : A.lost ⊆ A'.lost) (add : k ∈ A'.lost) : A.lost.card < A'.lost.card := by
  have h := card_le_card (insert_subset add keep)
  rw [card_insert_of_notMem fresh.fresh] at h
  exact h

end Archive

/-- Run whole passes. A return value of none means the fuel ran
out. A certified execution will never take that branch. -/
def drive {S O : Type} (pass : S → O ⊕ S) : ℕ → S → Option O
  | 0, _ => none
  | n+1, s => match pass s with
    | .inl out => some out
    | .inr next => drive pass n next

structure Engine (S O R : Type) where
  pass : S → O ⊕ S
  init : S
  view : S → Archive R
  inv : S → Prop
  H : ℕ
  b : ℕ
  M : ℕ
  T : ℕ

namespace Engine
variable {S O : Type} (E : Engine S O R)
def fuel := limit E.H E.b E.M E.T + 1
def run := drive E.pass E.fuel E.init

structure Valid (good : O → Prop) : Prop where
  start : E.inv E.init
  bounded : ∀ s, E.inv s → (E.view s).Valid E.H E.b E.M E.T
  return_ok : ∀ s, E.inv s → ∀ o, E.pass s = .inl o → good o
  inner : ∀ s, E.inv s → ∀ t, E.pass s = .inr t →
    E.inv t ∧ (E.view s).lost ⊆ (E.view t).lost ∧
      ∃ k ∈ (E.view t).lost, (E.view s).Newer k

variable {E} {good : O → Prop} (h : E.Valid good)
include h

theorem Valid.drive_ok (n : ℕ) (s : S) (hs : E.inv s)
    (enough : E.fuel ≤ n + (E.view s).lost.card) :
    ∃ o, drive E.pass n s = some o ∧ good o := by
  induction n generalizing s with
  | zero =>
    have bound := (h.bounded s hs).bound
    unfold fuel at enough
    omega
  | succ n ih =>
    cases eq : E.pass s with
    | inl o => exact ⟨o,by simp [drive,eq],h.return_ok s hs o eq⟩
    | inr t =>
      obtain ⟨ht,keep,k,mem,fresh⟩ := h.inner s hs t eq
      have inc := Archive.step fresh keep mem
      simpa only [drive,eq] using ih t ht (by omega)

theorem Valid.done : ∃ o, E.run = some o ∧ good o :=
  h.drive_ok E.fuel E.init h.start (Nat.le_add_right ..)

end Engine
end Polylog.Work
