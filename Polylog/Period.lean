import Polylog.Stream

/-! A record uses only the stamps of its two endpoints to validate
a whole epoch. The row set can be smaller than its tracked domain. -/
namespace Polylog.Motion
open Finset
variable {V A : Type} {S : ℕ → Finset (V × A)} {f : ℕ → V × A → ℚ}
    {N b L : ℕ} {c : ℕ → ℚ} {η z : ℚ} {Y : ℕ → Finset V}

def tag (c : ℕ → ℚ) (Y : ℕ → Finset V) (b : ℕ) (z : ℚ) (L i : ℕ) :=
  stamp (allowance b z L) b (c i) (Y i).card

structure Period (Y : ℕ → Finset V) (N b : ℕ) (z : ℚ) (L : ℕ)
    (c : ℕ → ℚ) (η : ℚ) : Prop where
  hl : 0 < L
  hb : 0 < b
  hz : 0 < z
  grows : ∀ i j, i ≤ j → j ≤ N → Y i ⊆ Y j
  size : (Y 0).card ≤ 2^L
  small : 2^L*η ≤ allowance b z L
  same : tag c Y b z L 0 = tag c Y b z L N

namespace Period
variable (p : Period Y N b z L c η)
include p

theorem pos : 0 < allowance b z L := by
  have := p.hl
  have := p.hb
  have zpos := p.hz
  unfold allowance
  positivity

theorem stable (nn : 0 ≤ c 0) (mono : c 0 ≤ c N) :
    c N - c 0 < allowance b z L ∧ 100*(((Y N).card:ℚ)-(Y 0).card) < b :=
  same_stamp p.pos (by exact_mod_cast p.hb) nn mono
    (card_le_card (p.grows 0 N (Nat.zero_le _) le_rfl)) p.same

theorem arrive [DecidableEq V] (nn : 0 ≤ c 0) (mono : c 0 ≤ c N) :
    100*(Y N \ Y 0).card ≤ b := by
  have sub := p.grows 0 N (Nat.zero_le _) le_rfl
  have h := (p.stable nn mono).2.le
  rw [card_sdiff_of_subset sub]
  rw [← Nat.cast_sub (card_le_card sub)] at h
  exact_mod_cast h

theorem segment (w : Trace S f N c η) {T : Finset V} {B : Finset A}
    (rows : T ⊆ Y 0) (seen : ∀ i ≤ N, T ×ˢ B ⊆ S i) :
    Segment T B f N b z L η c := by
  have e := (p.stable (w.nonneg 0 (Nat.zero_le _)) (w.mono 0 N (Nat.zero_le _) le_rfl)).1
  refine ⟨p.hl,p.hb,p.hz,w.en,(card_le_card rows).trans p.size,p.small,?_,?_⟩
  · intro i j ij endTime
    exact restrict (seen i (ij.trans endTime)) (w.step i j ij endTime)
  · intro i hi
    linarith only [w.mono _ _ hi le_rfl,e]

end Period
end Polylog.Motion

namespace Polylog.Anchor
open Finset Shared Motion
variable {V : Type} [DecidableEq V] {Y : ℕ → Finset V} {N K L : ℕ}
    {c : ℕ → ℚ} {η ρ : ℚ} {f : ℕ → V × V → ℚ}
    {G : Graph V} {B : ℚ}

theorem scene_of_tag (p : Period Y N (Quota.threshold K) ρ L c η)
    (w : Trace (fun i => Y i ×ˢ Y i) f N c η) {order : List V}
    (ord : ∀ u, u ∈ order ↔ u ∈ Y 0)
    (old : Basic G B (Y 0) 1 (fun u v => f 0 (u,v)))
    (cur : Basic G B (Y N) 1 (fun u v => f N (u,v))) :
    let F := observed (Y 0) (Y N) order f N K ρ
    F.Valid G B ∧ F.Motion := by
  refine observed_valid (L := L) (η := η) (c := c) ?_ (p.grows 0 N (Nat.zero_le _) le_rfl)
    (p.arrive (w.nonneg 0 (Nat.zero_le _)) (w.mono 0 N (Nat.zero_le _) le_rfl))
    ord old cur
  apply p.segment w (Subset.refl _)
  intro i hi
  have sub := p.grows 0 i (Nat.zero_le _) hi
  exact product_subset_product sub sub

end Polylog.Anchor

