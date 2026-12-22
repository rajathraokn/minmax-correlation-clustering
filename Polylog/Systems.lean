import Polylog.Extend
import Polylog.Load

/-! A grammar of homogeneous retained systems. Each retained query has
one copy of its child system, and an absolute mass. -/
namespace Polylog.Shared
open Finset
variable {V : Type} (G : Graph V) (B : ℚ)

def Positive (Y : Finset V) (m : ℚ) (x : Matrix V) :=
  ∀ u ∈ Y, ∑ v ∈ Y, G.pos u v*x u v ≤ m*B

def Basic (Y : Finset V) : System V := fun m x =>
  0 ≤ m ∧ (∀ u v, 0 ≤ x u v ∧ x u v ≤ m) ∧
  (∀ u ∈ Y, x u u = 0) ∧
  (∀ u ∈ Y, ∀ v ∈ Y, x u v = x v u) ∧
  (∀ u ∈ Y, ∀ v ∈ Y, ∀ w ∈ Y, x u w ≤ x u v + x v w) ∧
  Positive G B Y m x

theorem basic_homogeneous (Y : Finset V) : Homogeneous (Basic G B Y) := by
  rintro m x ⟨nm,box,diag,sym,tri,pay⟩ a ha
  refine ⟨mul_nonneg ha nm,fun u v => ⟨mul_nonneg ha (box u v).1,
    mul_le_mul_of_nonneg_left (box u v).2 ha⟩,?_,?_,?_,?_⟩
  · intro u hu
    simp [scale,diag u hu]
  · intro u hu v hv
    simp only [scale,sym u hu v hv]
  · intro u hu v hv w hw
    unfold scale
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (tri _ hu _ hv _ hw) ha
  · intro u hu
    have le := mul_le_mul_of_nonneg_left (pay u hu) ha
    rw [mul_sum] at le
    unfold scale
    simpa only [mul_assoc,mul_left_comm,mul_comm] using le

theorem dis_basic {Y : Finset V} (f : V → ℕ) (pay : Positive G B Y 1 (Labels.dis f)) :
    Basic G B Y 1 (Labels.dis f) := by
  refine ⟨by norm_num,?_,?_,?_,?_,pay⟩
  · intro u v
    unfold Labels.dis
    split <;> norm_num
  · simp [Labels.dis]
  · intro u _ v _
    simp [Labels.dis,eq_comm]
  · intro u _ v _ w _
    unfold Labels.dis
    split_ifs <;> first | (exfalso; omega) | norm_num

theorem restrict_positive {Y Z : Finset V} (f : V → ℕ) (sub : Z ⊆ Y)
    (pay : Positive G B Y 1 (Labels.dis f)) : Positive G B Z 1 (Labels.dis f) := by
  intro u hu
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
    mul_nonneg (G.pos_nn _ _) ?_) (pay _ (sub hu))
  unfold Labels.dis
  split <;> norm_num

/-- Z is the domain tag at failure. The integer counts the number of
retained blocks in the syntax. No normalization is substituted into a
child system. -/
inductive Built : Finset V → System V → ℕ → Prop
  | start (Y) : Built Y (Basic G B Y) 0
  | grow {Y Z K n} (sub : Y ⊆ Z) (old : Built Y K n) :
      Built Z (fun h x => Basic G B Z h x ∧ K h x) n
  | add {Y Z K T n k} (sub : Z ⊆ Y) (i : Query V)
      (left : i.A ⊆ Z) (right : i.D ⊆ Z) (old : Built Y K n) (child : Built Z T k) :
      Built Y (fun h x => K h x ∧ retain i T h x) (n+k+1)

variable {G B} {Y : Finset V} {K : System V} {n : ℕ}

theorem Built.homogeneous (h : Built G B Y K n) : Homogeneous K := by
  induction h with
  | start => exact basic_homogeneous G B _
  | grow _ _ ih =>
    rintro m x ⟨p,q⟩ a ha
    exact ⟨basic_homogeneous _ _ _ _ _ p _ ha,ih _ _ q _ ha⟩
  | add _ _ _ _ _ _ ih child =>
    rintro m x ⟨p,q⟩ a ha
    exact ⟨ih _ _ p _ ha,retain_homogeneous child _ _ q _ ha⟩

theorem Built.valid (h : Built G B Y K n) (f : V → ℕ)
    (pay : Positive G B Y 1 (Labels.dis f)) : K 1 (Labels.dis f) := by
  induction h with
  | start => exact dis_basic G B f pay
  | grow sub _ ih =>
    exact ⟨dis_basic G B f pay,ih (restrict_positive G B f sub pay)⟩
  | add sub i _ _ _ child ih ic =>
    exact ⟨ih pay,retain_valid i child.homogeneous f (ic (restrict_positive G B f sub pay))⟩

theorem Built.basic (h : Built G B Y K n) {m x} (ok : K m x) :
    Basic G B Y m x := by
  induction h with
  | start => exact ok
  | grow => exact ok.1
  | add _ _ _ _ _ _ ih _ => exact ih ok.1

theorem positive_of_cost {f : V → ℕ} (load : ∀ u ∈ G.verts, G.load f u ≤ B) :
    Positive G B G.verts 1 (Labels.dis f) := by
  intro u hu
  rw [one_mul]
  refine le_trans (sum_le_sum fun v _ => ?_) (load u hu)
  by_cases eq : f u = f v
  · simpa [Labels.dis,eq] using G.neg_nn u v
  · simp [Labels.dis,eq]

theorem root_valid (h : Built G B G.verts K n) (f : V → ℕ)
    (load : ∀ u ∈ G.verts, G.load f u ≤ B) :
    K 1 (Labels.dis f) := h.valid f (positive_of_cost load)

end Polylog.Shared

