import Polylog.Scale
import Polylog.Work

/-! A record needs three integer exponents. The one inequality
U ≤ a·ν^m handles the full path of old calls. A nonempty window
resets a to twice the padding exponent. -/
namespace Polylog.Work
open Radius
structure Frame where
  U : ℕ
  a : ℕ
  m : ℕ

namespace Frame
variable (A : Scale) (F : Frame)
def first : Frame := ⟨A.h + (A.L-1), A.h, A.J⟩
def k := 2^(F.U-F.a)
def M := 2^(F.U-A.h)
def D := F.k * F.M A
def s (j : ℕ) := cap F.U F.a A.ν j
def x (j : ℕ) := F.a*A.ν^j
def Q (j : ℕ) := 2^(F.x A j)
def old (j : ℕ) : Frame := ⟨F.U,F.x A (j+1),F.m-(j+1)⟩
def window (j : ℕ) : Frame := ⟨A.h+(F.U-F.x A j),2*A.h,A.J⟩

structure Valid : Prop where
  params : A.Valid
  above : A.h ≤ F.a
  fit : F.a ≤ F.U
  bound : F.U ≤ 2*A.L
  depth : F.m ≤ A.J
  finish : F.U ≤ F.a*A.ν^F.m

variable {A F} {j : ℕ}

theorem first_valid (p : A.Valid) : (first A).Valid A := by
  have hh : 0 < A.h := Nat.clog_pos (by decide : 1 < 2) (by have := p.hl; omega)
  have := A.pad_log
  have bound : A.h+(A.L-1) ≤ 2*A.L := by omega
  refine ⟨p,le_rfl,Nat.le_add_right ..,bound,le_rfl,?_⟩
  exact bound.trans (p.budget.trans (Nat.le_mul_of_pos_left _ hh))

theorem first_size {n : ℕ} (hn : 0 < n) (eq : A.L = Nat.clog 2 (2*n)) :
    n ≤ (first A).k ∧ (first A).k < 2*n := by
  have pos : 0 < A.L := eq.symm ▸ Nat.clog_pos (by decide : 1 < 2) (by omega)
  have top : 2*n ≤ 2^A.L := eq.symm ▸ Nat.le_pow_clog (by decide : 1 < 2) _
  rw [show 2^A.L = 2*2^(A.L-1) by rw [← pow_succ',Nat.sub_add_cancel pos]] at top
  simp only [first,k,Nat.add_sub_cancel_left]
  refine ⟨by omega,?_⟩
  rw [eq]
  exact Nat.pow_pred_clog_lt_self 2 (by omega)

theorem pos_iff : 0 < F.s A j ↔ F.x A j ≤ F.U := by
  unfold s cap x
  split
  · exact iff_of_true (by positivity) (by assumption)
  · exact iff_of_false (by omega) (by assumption)

variable (p : F.Valid A)
include p

theorem Valid.capacity : F.k ≤ F.M A := by
  have := p.above
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem Valid.identity : A.H * F.M A = 2^F.U := by
  unfold Scale.H M
  rw [← pow_add,Nat.add_sub_of_le (p.above.trans p.fit)]

theorem Valid.zero : F.s A 0 = F.k := by simp [s,cap,k,p.fit]

theorem Valid.lower (j : ℕ) : F.a ≤ F.x A j :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by have := p.params.hn; omega))

theorem Valid.q (j : ℕ) : A.H ≤ F.Q A j :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (p.above.trans (p.lower j))

theorem Valid.small (j : ℕ) : F.s A j ≤ F.k := by
  unfold s cap
  split
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left (p.lower j) _)
  · exact Nat.zero_le _

theorem Valid.last : F.s A (F.m+1) = 0 := by
  have hp := p.params
  have hh : 0 < A.h := Nat.clog_pos (by decide : 1 < 2) (by have := hp.hl; omega)
  have ht := Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_right₀ hp.hn (Nat.lt_succ_self F.m)) (hh.trans_le p.above)
  exact Nat.eq_zero_of_not_pos (fun h => (p.finish.trans_lt ht).not_ge (pos_iff.mp h))

theorem Valid.quota (j : ℕ) : A.H * F.s A (j+1) ≤ F.s A j :=
  (Nat.mul_le_mul_right _ (p.q j)).trans (shrink p.params.hn _)

theorem Valid.next (le : j ≤ F.m) (pos : 0 < F.s A (j+1)) :
    j < F.m ∧ (F.old A j).Valid A ∧ (F.old A j).k = F.s A (j+1) := by
  have lt : j < F.m := by
    rcases le.eq_or_lt with rfl|a
    · rw [p.last] at pos; omega
    · exact a
  have fit := pos_iff.mp pos
  refine ⟨lt,⟨p.params,p.above.trans (p.lower _),fit,p.bound,
    (Nat.sub_le ..).trans p.depth,?_⟩,?_⟩
  · simp only [old,x,mul_assoc,← pow_add,Nat.add_sub_of_le lt]
    exact p.finish
  · unfold old k s cap
    unfold x at fit
    rw [ite_eq_left fit]
    rfl

theorem Valid.fresh (big : A.H ≤ F.s A j) :
    (F.window A j).Valid A ∧ (F.window A j).M A = F.s A j ∧
    A.H * (F.window A j).k = F.s A j := by
  have hh : 0 < A.h := Nat.clog_pos (by decide : 1 < 2) (by have := p.params.hl; omega)
  have ok := pos_iff.mp ((lt_of_lt_of_le (by decide : 0 < 2) p.params.two).trans_le big)
  have eq : F.s A j = 2^(F.U-F.x A j) := by exact ite_eq_left ok
  rw [eq] at big ⊢
  have fit : A.h ≤ F.U-F.x A j := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp big
  have low := p.above.trans (p.lower j)
  have bound : A.h+(F.U-F.x A j) ≤ 2*A.L := by have := p.bound; omega
  simp only [window,k,M,Nat.add_sub_cancel_left]
  refine ⟨⟨p.params,by dsimp; omega,by dsimp; omega,bound,le_rfl,?_⟩,trivial,?_⟩
  · exact bound.trans (p.params.budget.trans (Nat.le_mul_of_pos_left _ (show 0 < 2*A.h by omega)))
  · unfold Scale.H
    rw [← pow_add,show A.h+(A.h+(F.U-F.x A j)-2*A.h) = F.U-F.x A j by omega]

end Frame
end Polylog.Work

