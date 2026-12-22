import Polylog.History
import Mathlib.Data.Finset.Max

/-! Pair the j-th radius with the j-th capacity throughout. There is
one record per level. Failure at a level witnesses sparsity at the next
level, so a maximal sparse level is dense for the next radius. -/
namespace Polylog.Anchor
open Finset Shared
variable {V : Type} [DecidableEq V]

structure Series (V : Type) where
  Y : Finset V
  d : Matrix V
  m : ℕ
  s : ℕ → ℕ
  F : ℕ → Scene V
  order : List V

namespace Series
variable (T : Series V)
def active (j : ℕ) := j ≤ T.m ∧ 0 < T.s j
instance (j) : Decidable (T.active j) := by unfold active; infer_instance

structure Valid (G : Graph V) (B : ℚ) : Prop where
  first : 0 < T.s 0
  last : T.s (T.m+1) = 0
  size : T.Y.card ≤ T.s 0
  ord : ∀ u ∈ T.Y, u ∈ T.order
  scene : ∀ j, T.active j → (T.F j).Valid G B
  set : ∀ j, T.active j → (T.F j).Y = T.Y
  metric : ∀ j, T.active j → (T.F j).d = T.d
  threshold : ∀ j, T.active j → (T.F j).h = Quota.density (T.s (j+1))
  bound : ∀ j, T.active j → (T.F j).b ≤ T.s j
  next : ∀ j, T.active j → T.active (j+1) → (T.F (j+1)).radius = (T.F j).ρ

def sparse (j : ℕ) (u : V) :=
  j = 0 ∨ 8*(ball T.Y T.d (T.F j).radius u).card ≤ T.s j
instance (j u) : Decidable (T.sparse j u) := by unfold sparse; infer_instance

structure Eligible (Z : Finset V) (j : ℕ) (x c : V) : Prop where
  live : T.active j
  center : x ∈ Z
  dense : ∀ u ∈ Z, (T.F j).dense u
  anchor : c ∈ (T.F j).anchors
  near : avg ((T.F j).A c) ((T.F j).d x) ≤ 11*(T.F j).ρ
  count : ((T.F j).localSet c).card ≤ T.s j

variable {T} {G : Graph V} {B : ℚ} {Z : Finset V} (h : T.Valid G B)
include h

theorem Valid.choose (sub : Z ⊆ T.Y) (ne : Z.Nonempty) :
    ∃ j x c, T.Eligible Z j x c := by
  let L := (range (T.m+1)).filter fun j =>
    0 < T.s j ∧ ∃ x ∈ Z, T.sparse j x
  obtain ⟨z,hz⟩ := ne
  have zero : 0 ∈ L := mem_filter.mpr
    ⟨mem_range.mpr (by omega),h.first,z,hz,Or.inl rfl⟩
  let j := L.max' ⟨0,zero⟩
  obtain ⟨rangeJ,pos,x,hx,sparse⟩ := mem_filter.mp (L.max'_mem ⟨0,zero⟩)
  have ja : T.active j := ⟨Nat.le_of_lt_succ (mem_range.mp rangeJ),pos⟩
  have p := h.scene j ja
  have mem (u) (hu : u ∈ Z) : u ∈ (T.F j).Y := (h.set j ja).symm ▸ sub hu
  have dense (u) (hu : u ∈ Z) : (T.F j).dense u := by
    let N := ball (T.F j).Y (T.F j).d (T.F j).ρ u
    have self : u ∈ N := mem_filter.mpr
      ⟨mem u hu,(p.cur.2.2.1 u (mem u hu)).trans_le p.pos.le⟩
    have count : 0 < N.card := card_pos.mpr ⟨u,self⟩
    unfold Scene.dense
    rw [h.threshold j ja]
    apply Quota.dense count
    by_contra! bad
    have big : 0 < T.s (j+1) := by omega
    have jb : T.active (j+1) := by
      refine ⟨?_,big⟩
      have := ja.1
      by_contra! larger
      rw [show j = T.m by omega,h.last] at big
      omega
    have small : T.sparse (j+1) u := by
      right
      rw [h.next j ja jb,← h.set j ja,← h.metric j ja]
      exact bad.le
    have later : j+1 ∈ L := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le jb.1),big,u,hu,small⟩
    exact (Nat.not_succ_le_self j) (L.le_max' _ later)
  obtain ⟨c,hc,now,_⟩ := p.assign (mem _ hx) (dense _ hx)
  refine ⟨j,x,c,ja,hx,dense,hc,now,p.registered (mem _ hx) hc now (h.bound j ja) ?_⟩
  rcases sparse with e|e
  · left
    change j = 0 at e
    rw [h.set j ja,e]
    exact h.size
  · right
    rw [h.set j ja,h.metric j ja]
    exact e

end Series
end Polylog.Anchor

