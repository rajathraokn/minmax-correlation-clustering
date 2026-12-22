import Polylog.Descent
import Polylog.Measure

/-! Generate every scene from an old optimizer history. Radii, capacities
and targets are parameters of the request, independent of the history. -/
namespace Polylog.Fund
open Anchor Shared Motion Work Finset
variable {V : Type} [LinearOrder V]

structure Tape (V : Type) where
  Y : ℕ → Finset V
  f : ℕ → V × V → ℚ
  N : ℕ
  clock : ℕ → ℚ
  error : ℚ

structure Schedule (V : Type) where
  scale : Scale
  frame : Frame
  old : ℕ → Tape V

namespace Schedule
variable (D : Schedule V) (r : Request V) (P : Plan V)

def s := D.frame.s D.scale
def rho (u : ℚ) (j : ℕ) := u/Plan.C^(j+1)

def scene (j : ℕ) :=
  let t := D.old j
  observed (t.Y 0) (t.Y t.N) (t.Y 0).sort t.f t.N (D.s (j+1)) (rho r.τ j)

def series : Series V := ⟨r.Y,r.d,r.m,D.s,D.scene r,r.Y.sort⟩

structure Aligned : Prop where
  params : D.frame.Valid D.scale
  levels : D.scale.L = P.L
  depth : D.scale.J = P.J
  capacity : D.frame.k = r.k
  rem : D.frame.m = r.m
  rad : 0 < r.τ
  scaled : P.Scaled r.m r.τ
  vertices : r.Y ⊆ P.G.verts
  size : r.Y.card ≤ r.k
  globalSize : 2*P.G.verts.card ≤ 2^P.L

structure Current (j : ℕ) : Prop where
  feed : Feed P.G P.B (D.old j).Y (D.old j).f (D.old j).N (D.old j).clock (D.old j).error
  last : (D.old j).Y (D.old j).N = r.Y
  point : (fun u v => (D.old j).f (D.old j).N (u,v)) = r.d
  small : 2^P.L * (D.old j).error ≤ allowance (Quota.threshold (D.s (j+1))) (rho r.τ j) P.L
  same : tag (D.old j).clock (D.old j).Y (Quota.threshold (D.s (j+1))) (rho r.τ j) P.L 0 =
    tag (D.old j).clock (D.old j).Y (Quota.threshold (D.s (j+1))) (rho r.τ j) P.L (D.old j).N

theorem radius (j : ℕ) : (D.scene r j).radius * Plan.C^j = r.τ := by
  change Plan.C * (r.τ/Plan.C^(j+1)) * Plan.C^j = _
  have hn : Plan.C ≠ 0 := by norm_num [Plan.C]
  rw [pow_succ]
  field_simp

theorem adjacent (j : ℕ) : (D.scene r (j+1)).radius = (D.scene r j).ρ := by
  change Plan.C * (r.τ/Plan.C^(j+1+1)) = r.τ/Plan.C^(j+1)
  have hn : Plan.C ≠ 0 := by norm_num [Plan.C]
  rw [pow_succ Plan.C (j+1)]
  field_simp

variable {D r P} (a : D.Aligned r P)
include a

theorem Aligned.observed {j : ℕ} (p : D.Current r P j) :
    (D.scene r j).Valid P.G P.B ∧ (D.scene r j).Motion := by
  have hl := a.params.params.hl
  rw [a.levels] at hl
  have rad : 0 < rho r.τ j := by
    have := a.rad
    unfold rho Plan.C
    positivity
  have sub := p.feed.grows 0 (D.old j).N (Nat.zero_le _) le_rfl
  rw [p.last] at sub
  have size := (card_le_card (sub.trans a.vertices)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans a.globalSize)
  exact p.feed.scene hl rad size p.small p.same (fun _ => mem_sort ..)

theorem Aligned.series_ok (h : ∀ j, (D.series r).active j → D.Current r P j) :
    (D.series r).Valid P.G P.B := by
  have init : D.s 0 = r.k := a.params.zero.trans a.capacity
  refine ⟨?_,?_,?_,fun u hu => (mem_sort ..).mpr hu,
    fun j hj => (a.observed (h j hj)).1,fun j hj => (h j hj).last,
    fun j hj => (h j hj).point,fun _ _ => rfl,?_,fun j _ _ => D.adjacent r j⟩
  · change 0 < D.s 0
    rw [init,← a.capacity]
    unfold Frame.k
    positivity
  · change D.s (r.m+1) = 0
    rw [← a.rem]
    exact a.params.last
  · exact a.size.trans_eq init.symm
  · intro j live
    have shrink : D.s (j+1) ≤ D.s j :=
      (Nat.le_mul_of_pos_left _ (show 0 < D.scale.H by have := a.params.params.two; omega)).trans
        (a.params.quota j)
    have le : Quota.threshold (D.s (j+1)) ≤ D.s j :=
      (Quota.parameters _).2.2.trans (max_le live.2 shrink)
    change (↑(Quota.threshold (D.s (j+1))) : ℚ) ≤ ↑(D.s j)
    exact_mod_cast le

end Schedule
end Polylog.Fund
