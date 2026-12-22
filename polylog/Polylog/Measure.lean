import Polylog.Fuel
import Polylog.Feed
import Polylog.Search

/-! Connect the numerical bounds with the actual scale factors and
joint optimizer. A late old record uses the clock span over its own
lifetime. Joint records can use zero as the start of the clock. -/
namespace Polylog.Work
open Fund Motion Shared Anchor
variable {V : Type} {G : Graph V} {P : Plan V} {A : Scale}

def chooseScale (n e : ℕ) : Scale := ⟨Graph.level n,2^e⟩

theorem choose_valid {n e : ℕ} (hn : 0 < n) (he : 0 < e) : (chooseScale n e).Valid :=
  ⟨Nat.clog_pos (by decide : 1 < 2) (by omega),
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ e from he)⟩

theorem sweep_bound {n e : ℕ} (hn : 0 < n) (he : 0 < e) :
    (chooseScale n e).fuel ≤ (16*n^2)^(28*(2^e+150)+5) :=
  (choose_valid hn he).fuel_bound hn rfl

theorem radius_range {j m : ℕ} {τ ρ : ℚ} (l : P.L = A.L) (d : P.J = A.J)
    (h : P.Scaled m τ) (le : j ≤ m) (pos : 0 ≤ ρ)
    (r : (Plan.C*ρ)*Plan.C^j = τ) : 1 ≤ ρ*A.Z := by
  have b := h.radial le r (mul_nonneg (by norm_num [Plan.C]) pos)
  apply b.trans_eq
  unfold Plan.denom Plan.C Plan.R Scale.Z Scale.R
  rw [l,d,pow_succ]
  push_cast
  ring

theorem width_range {w : ℚ} (l : P.L = A.L) (d : P.J = A.J) (eq : P.denom*w = 1) :
    1 ≤ w*A.Z := by
  have e : w*A.Z = P.denom*w*(4*Plan.C^(P.J+1)) := by
    unfold Plan.denom Plan.C Plan.R Scale.Z Scale.R
    rw [l,d]
    push_cast
    ring
  rw [e,eq,one_mul]
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num [Plan.C]))

namespace Frame
variable {F : Frame} {j : ℕ} (v : F.Valid A)
include v

theorem old_reading {z x y : ℚ} {m : ℕ} (hz : 1 ≤ z*A.Z) (nn : 0 ≤ x)
    (xy : x ≤ y) (span : y-x ≤ 2*(F.M A:ℚ)^2) (size : m ≤ F.k) :
    F.Seen A j ⟨x,y,m,z⟩ := by
  have one : (1:ℚ) ≤ F.X A j := by
    exact_mod_cast (show 1 ≤ F.X A j by have := (v.major j).1; omega)
  refine ⟨hz,nn,xy,size,span.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one)

variable [DecidableEq V] {B : ℚ} {S : Scene V}

theorem joint_reading {T : Table V} {p : S.Valid G B} {U : Form.Run (T.form p)}
    (ok : U.Valid) (endSet : S.Y = U.Y U.N) (size : S.Y.card ≤ F.k)
    (level : S.h = Quota.density (F.s A (j+1))) (w : 1 ≤ T.width*A.Z) :
    F.Seen A j ⟨0,U.stream.clock U.N,S.Y.card,T.width⟩ := by
  have le : (U.Y U.N).card ≤ F.M A := by rw [← endSet]; exact size.trans v.capacity
  have many := v.pairs p size level T
  have dim : U.stream.d ≤ (F.X A j)^2*(F.M A)^2 := by
    change (U.Y U.N).card * ((T.pairs S).card * (U.Y U.N).card) ≤ _
    rw [mul_left_comm,← sq]
    exact Nat.mul_le_mul many (Nat.pow_le_pow_left le _)
  refine ⟨w,le_rfl,ok.checked.trace.nonneg _ le_rfl,size,?_⟩
  simp only [sub_zero]
  apply (ok.checked.upper le_rfl).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast dim) (by norm_num : (0:ℚ) ≤ 2)

theorem pair_number (p : S.Valid G B) (size : S.Y.card ≤ F.k)
    (level : S.h = Quota.density (F.s A (j+1))) (T : Table V) (i : T.PairId S) :
    (T.pairOrder S).idxOf i < (F.X A j)^2 := by
  apply lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (T.covers p i))
  have nodup : (T.pairOrder S).Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup nodup]
  have sub : (T.pairOrder S).toFinset ⊆ (T.pairs S).attach := by
    intro x _
    exact Finset.mem_attach _ _
  exact (Finset.card_le_card sub).trans
    (Finset.card_attach.le.trans (v.pairs p size level T))

end Frame
end Polylog.Work

