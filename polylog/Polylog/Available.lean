import Polylog.Padded
import Polylog.Local
import Mathlib.Data.Finset.Sort

/-! The same exceptional set can be added to every prepared window.
The remaining points are covered by the padding at the joint baseline. -/
namespace Polylog.Padded
open Finset
variable {V I : Type}

structure Bank (V I : Type) where
  pts : Finset V
  y₀ : I → V → ℚ
  P : ℕ
  s : ℕ
  H : ℕ
  width : ℚ
  pos : 0 < width
  fit : 12*width*P = 1
  bound : pts.card ≤ s

namespace Bank
variable (B : Bank V I)

def available (i : I) := range B.P \ heavy B.pts (B.y₀ i) (1/8) B.width B.P B.s B.H

def count := B.P-8*B.H

theorem enough (i : I) : B.count ≤ (B.available i).card := by
  have b := heavy_bound B.pts (B.y₀ i) (1/8) B.width B.P B.s B.H B.pos B.bound
  unfold available count
  rw [card_sdiff_of_subset (show heavy _ _ _ _ _ _ _ ⊆ _ from filter_subset ..),card_range]
  omega

def slot (i : I) (j : ℕ) :=
  if h : j < (B.available i).card then
    ((B.available i).orderIsoOfFin rfl ⟨j,h⟩).val else B.P

theorem chosen (i : I) {j : ℕ} (hj : j < B.count) : B.slot i j ∈ B.available i := by
  have h := hj.trans_le (B.enough i)
  rw [slot,dite_eq_left h]
  exact ((B.available i).orderIsoOfFin rfl ⟨j,h⟩).property

theorem ordered (i : I) {j k : ℕ} (lt : j < k) (hk : k < B.count) :
    B.slot i j < B.slot i k := by
  have h := hk.trans_le (B.enough i)
  have g := lt.trans h
  rw [slot,slot,dite_eq_left g,dite_eq_left h]
  exact ((B.available i).orderIsoOfFin rfl).strictMono
    (show (⟨j,g⟩ : Fin (B.available i).card) < ⟨k,h⟩ from lt)

def windows (y : I → V → ℚ) : Windows V I where
  y := y
  width := B.width
  count := B.count
  start i j := 1/8+3*B.width*B.slot i j
  pos := B.pos
  space := by
    intro i j k lt hk
    have le : (B.slot i j:ℚ)+1 ≤ B.slot i k := by exact_mod_cast B.ordered i lt hk
    linarith only [mul_le_mul_of_nonneg_left le B.pos.le]

theorem layout (y : I → V → ℚ) (i : I) (j : ℕ) (hj : j < (B.windows y).count) :
    1/8 ≤ (B.windows y).start i j ∧
    (B.windows y).start i j+3*(B.windows y).width ≤ 3/8 := by
  have le : (B.slot i j:ℚ)+1 ≤ B.P := by
    exact_mod_cast mem_range.mp (mem_sdiff.mp (B.chosen i hj)).1
  simp only [windows]
  constructor
  · have := B.pos
    exact le_add_of_nonneg_right (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left le B.pos.le,B.fit]

theorem room {L R : ℕ} (hR : 0 < R) (size : B.P = 400*L*R) (le : B.H ≤ 2*L) :
    slots L R ≤ B.count := by
  unfold count
  have bound := slots_le L R hR
  have aux : 8*B.H ≤ 16*R*L := by nlinarith
  have fit : slots L R + 8*B.H ≤ B.P := by nlinarith only [bound,aux,size]
  omega

def pad (a : I × ℕ) :=
  B.pts.filter fun v => InI (1/8) B.width (B.slot a.1 a.2) (B.y₀ a.1 v)

theorem light {a : I × ℕ} (ha : a.2 < B.count) : 4*B.H*(B.pad a).card ≤ B.s := by
  obtain ⟨mem,skip⟩ := mem_sdiff.mp (B.chosen a.1 ha)
  exact not_lt.mp fun lt => skip (mem_filter.mpr ⟨mem,lt⟩)

variable [DecidableEq V]
def domain (E : Finset V) (a : I × ℕ) := B.pad a ∪ E

theorem capacity {a : I × ℕ} (ha : a.2 < B.count) (E : Finset V)
    (tiny : 2*B.H*E.card ≤ B.s) : B.H*(B.domain E a).card ≤ B.s := by
  have le := Nat.mul_le_mul_left B.H (card_union_le (B.pad a) E)
  unfold domain
  nlinarith [B.light ha]

theorem present {y : I → V → ℚ} {w : List (I × ℕ)} {a : I × ℕ} {u : V}
    (ha : a ∈ w) (hit : (B.windows y).member w u a = true)
    (E : Finset V)
    (stable : u ∉ E → u ∈ B.pts ∧ |y a.1 u-B.y₀ a.1 u| ≤ B.width/4) :
    u ∈ B.domain E a := by
  by_cases e : u ∈ E
  · exact mem_union_right _ e
  obtain ⟨mem,le⟩ := stable e
  obtain ⟨live,low⟩ := Bool.and_eq_true_iff.mp hit
  have lo := of_decide_eq_true low
  have hi := of_decide_eq_true (List.all_eq_true.mp live a ha)
  refine mem_union_left _ (mem_filter.mpr ⟨mem,?_⟩)
  simp only [Windows.left,windows] at lo hi
  constructor <;> linarith only [lo,hi,(abs_le.mp le).1,(abs_le.mp le).2]

end Bank
end Polylog.Padded

