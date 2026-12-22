import Polylog.Dyadic
import Polylog.Multiplicity

/-! Scale settings use two ceiling logarithms of integers. Round L+1
up to a power of two once for every level and every recursive call. -/
namespace Polylog.Work

structure Scale where
  L : ℕ
  ν : ℕ

namespace Scale
variable (A : Scale)
def J := Nat.clog A.ν (2*A.L)
def R := 2^A.J
def h := Nat.clog 2 (A.L+1)
def H := 2^A.h
def P := 400*A.L*A.R
def Z := 4 * (2^24)^(A.J+1) * (4800*A.L*A.R)
def cost := 20*(A.ν+150)

structure Valid : Prop where
  hl : 0 < A.L
  hn : 2 ≤ A.ν

variable {A} (p : A.Valid)
include p

theorem Valid.depth : A.J ≤ A.L := by
  apply (Nat.clog_le_iff_le_pow p.hn).mpr
  have two : 2*A.L ≤ 2^A.L := by
    have : A.L-1 < 2^(A.L-1) := Nat.lt_two_pow_self
    have h := p.hl
    calc 2*A.L ≤ 2*2^(A.L-1) := Nat.mul_le_mul_left _ (by omega)
         _ = 2^A.L := by rw [← pow_succ',Nat.sub_add_cancel h]
  exact two.trans (Nat.pow_le_pow_left p.hn _)

theorem Valid.budget : 2*A.L ≤ A.ν^A.J := Nat.le_pow_clog p.hn _

theorem Valid.reserve : A.R ≤ 4*A.L := by
  have l := p.hl
  have j : 0 < A.J := Nat.clog_pos p.hn (by omega)
  have last : A.ν^(A.J-1) < 2*A.L := Nat.pow_pred_clog_lt_self A.ν (by omega)
  have le := (Nat.pow_le_pow_left p.hn _).trans last.le
  unfold R
  calc 2^A.J = 2*2^(A.J-1) := by rw [← pow_succ',Nat.sub_add_cancel j]
       _ ≤ 4*A.L := by omega

theorem Valid.pad : A.L+1 ≤ A.H ∧ A.H ≤ 2*A.L := by
  have l := p.hl
  have j : 0 < A.h := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have last : 2^(A.h-1) < A.L+1 := Nat.pow_pred_clog_lt_self 2 (by omega)
  refine ⟨Nat.le_pow_clog (by decide : 1 < 2) _,?_⟩
  unfold H
  calc 2^A.h = 2*2^(A.h-1) := by rw [← pow_succ',Nat.sub_add_cancel j]
       _ ≤ 2*A.L := by omega

omit p in
theorem pad_log (A : Scale) : A.h ≤ A.L := by
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self

theorem Valid.two : 2 ≤ A.H := by
  have := p.hl
  exact le_trans (by omega) p.pad.1

theorem Valid.levels : A.J < A.H := lt_of_le_of_lt p.depth p.pad.1

theorem Valid.zpos : 0 < A.Z := by
  have := p.hl
  unfold Z R
  positivity

theorem Valid.large {Q : ℕ} (above : A.H ≤ Q) :
    100 ≤ Q^(A.ν+150) ∧ Motion.units A.L A.Z ≤ Q^(A.ν+150) ∧ A.P ≤ Q^(A.ν+150) := by
  have two := p.two.trans above
  have l : A.L ≤ Q := (Nat.le_succ _).trans (p.pad.1.trans above)
  have one : 0 < Q := by omega
  have four : 4 ≤ Q^2 := Nat.pow_le_pow_left two 2
  have r : A.R ≤ Q^3 := p.reserve.trans (by
    rw [show Q^3 = Q^2*Q by ring]
    exact Nat.mul_le_mul four l)
  have c : (2^24)^(A.J+1) ≤ Q^96 := by
    rw [pow_succ,← pow_mul,mul_comm 24,pow_mul]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left r 24)
      (Nat.pow_le_pow_left two 24)).trans_eq (by rw [← pow_mul,← pow_add])
  have big : 10^5 ≤ Q^17 :=
    le_trans (by decide : 10^5 ≤ 2^17) (Nat.pow_le_pow_left two _)
  have price : 4800 ≤ Q^13 :=
    le_trans (by decide : 4800 ≤ 2^13) (Nat.pow_le_pow_left two _)
  have den : 4800*A.L*A.R ≤ Q^17 :=
    (Nat.mul_le_mul (Nat.mul_le_mul price l) r).trans_eq (by ring)
  have cap : Motion.units A.L A.Z ≤ Q^133 :=
    (Nat.mul_le_mul (Nat.mul_le_mul big l)
      (Nat.mul_le_mul (Nat.mul_le_mul four c) den)).trans_eq (by ring)
  have loose : Q^17 ≤ Q^(A.ν+150) := Nat.pow_le_pow_right one (by omega)
  refine ⟨le_trans (by decide : 100 ≤ 10^5) (big.trans loose),
    cap.trans (Nat.pow_le_pow_right one (by omega)),?_⟩
  exact (Nat.mul_le_mul_right A.R (Nat.mul_le_mul_right A.L
    (by decide : 400 ≤ 4800))).trans (den.trans loose)

end Scale
end Polylog.Work

