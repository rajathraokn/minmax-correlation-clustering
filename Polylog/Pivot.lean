import Polylog.Forced

/-! A single radial lookup at the old representative decides the mode.
No tests over all points in the old piece are needed. -/
namespace Polylog.Windows
open Finset
variable {V I : Type}

structure Pivot (V : Type) where
  center : V
  r : ℚ
  d : V → V → ℚ
  t : V → V → ℚ
  old : V → V
  exc : V → Bool

namespace Pivot
variable (P : Pivot V)

def rad := P.d P.center
def mode (v : V) : Mode :=
  if P.exc v then
    if P.rad (P.old v) ≤ P.r/16384 then .inside
    else if P.r/5-P.r/65536 ≤ P.rad (P.old v) then .outside
    else .free
  else .free

def active (v : V) :=
  decide (P.rad v < P.r/4) && decide (P.mode v ≠ .outside)

def pool (Z : Finset V) := Z.filter fun v => P.active v = true
def free (v : V) := decide (P.rad v < P.r/4) && decide (P.mode v = .free)

def assemble (W : Windows V I) (w : List (I × ℕ)) (rep : I × ℕ → V → V) :
    Split W V := ⟨w,rep,fun v => P.exc v = true,P.old,P.mode,P.rad,P.r,P.d,P.t⟩

structure Geometry (Z : Finset V) : Prop where
  center : P.center ∈ Z
  pos : 0 < P.r
  self : P.rad P.center = 0
  radial : ∀ u ∈ Z, ∀ v ∈ Z, |P.rad u-P.rad v| ≤ P.d u v
  tri : ∀ u ∈ Z, ∀ v ∈ Z, P.d u v ≤ P.rad u + P.rad v
  old : ∀ u ∈ Z, P.exc u = true → |P.rad u-P.rad (P.old u)| ≤ P.r/65536

structure Signals (Z : Finset V) (W : Windows V I) : Prop where
  layout : ∀ i j, j < W.count →
    1/8 ≤ W.start i j ∧ W.start i j + 3*W.width ≤ 3/8
  low : ∀ u ∈ Z, P.exc u = false → P.rad u ≤ P.r/8192 → ∀ i, W.y i u ≤ 1/16
  high : ∀ u ∈ Z, P.exc u = false → P.r/6 ≤ P.rad u → P.rad u < P.r/4 →
    ∃ i, 1/2 ≤ W.y i u
  link : ∀ u ∈ Z, ∀ v ∈ Z, ∀ i, P.r/32 * (W.y i v-W.y i u) ≤ P.t u v

variable {P} {W : Windows V I} {Z : Finset V} {w : List (I × ℕ)}

theorem mode_rigid {u v} (hu : P.exc u = true) (hv : P.exc v = true)
    (eq : P.old u = P.old v) : P.mode u = P.mode v := by simp [mode,hu,hv,eq]

theorem fallback {u} (reg : P.exc u ≠ true) : P.mode u = .free := by
  simp [mode,reg]

theorem Geometry.forced (g : P.Geometry Z) (u) (hu : u ∈ Z) (ex : P.exc u = true) :
    (P.mode u = .inside → P.rad u ≤ P.r/16384+P.r/65536) ∧
    (P.mode u = .outside → P.r/5-2*(P.r/65536) ≤ P.rad u) ∧
    (P.mode u = .free → P.rad u < P.r/5) := by
  have E := abs_le.mp (g.old u hu ex)
  simp only [mode,ex,ite_true]
  split_ifs <;> simp <;> linarith

theorem Geometry.pivot (g : P.Geometry Z) :
    P.center ∈ P.pool Z ∧ (P.exc P.center = true → P.mode P.center = .inside) := by
  have low : P.rad P.center < P.r/4 := by linarith [g.pos,g.self]
  have yes (ex : P.exc P.center = true) : P.mode P.center = .inside := by
    have le : P.rad (P.old P.center) ≤ P.r/16384 := by
      linarith [(abs_le.mp (g.old _ g.center ex)).1,g.pos,g.self]
    simp [mode,ex,le]
  refine ⟨mem_filter.mpr ⟨g.center,?_⟩,yes⟩
  have no : P.mode P.center ≠ .outside := by
    by_cases ex : P.exc P.center = true
    · simp [yes ex]
    · simp [fallback ex]
  simp [active,low,no]

theorem ready (g : P.Geometry Z) (sig : P.Signals Z W)
    (rep : I × ℕ → V → V)
    (cover : ∀ i, i ∈ w.map Prod.fst) (valid : ∀ a ∈ w, a.2 < W.count)
    (small : ∀ a ∈ w, ∀ x, W.member w x a = true →
      |W.y a.1 x - W.y a.1 (rep a x)| ≤ W.width/2) :
    (P.assemble W w rep).Ready (↑Z) := by
  refine ⟨g.pos,g.radial,fun _ _ _ _ _ _ eu ev eq => mode_rigid eu ev eq,
    fun _ _ e => fallback e,?_,?_,?_,?_,?_,small,fun u hu v hv a _ => sig.link u hu v hv a.1⟩
  · intro u hu _ m
    by_cases ex : P.exc u = true
    · exact (g.forced u hu ex).1 m
    · change P.mode u = .inside at m
      simp [fallback ex] at m
  · intro u hu _ m
    by_cases ex : P.exc u = true
    · exact (g.forced u hu ex).2.1 m
    · change P.mode u = .outside at m
      simp [fallback ex] at m
  · exact fun u hu _ m ex => (g.forced u hu ex).2.2 m
  · intro u hu reg low a ha
    have f : P.exc u = false := Bool.eq_false_iff.mpr reg
    exact (sig.low u hu f low a.1).trans_lt
      (lt_of_lt_of_le (by norm_num) (sig.layout a.1 a.2 (valid a ha)).1)
  · intro u hu reg l r
    obtain ⟨i,hi⟩ := sig.high u hu (Bool.eq_false_iff.mpr reg) l r
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (cover i)
    subst i
    exact ⟨a,ha,((sig.layout a.1 a.2 (valid a ha)).2.trans (by norm_num : (3:ℚ)/8 ≤ 1/2)).trans hi⟩

theorem keeps_center {rep} (g : P.Geometry Z)
    (ok : (P.assemble W w rep).Ready (↑Z)) :
    (P.assemble W w rep).choose P.center = true := by
  by_cases ex : P.exc P.center = true
  · have low : P.rad P.center < P.r/4 := by linarith [g.pos,g.self]
    simp [Split.choose,assemble,low,g.pivot.2 ex]
  · apply Split.close_kept ok g.center ex
    change P.rad P.center ≤ P.r/8192
    linarith [g.pos,g.self]

theorem diameter {rep} (g : P.Geometry Z)
    (ok : (P.assemble W w rep).Ready (↑Z)) {u v} (hu : u ∈ Z) (hv : v ∈ Z)
    (yes : (P.assemble W w rep).choose u = true)
    (yes' : (P.assemble W w rep).choose v = true) : P.d u v < P.r := by
  have a : P.rad u < P.r/5 := Split.within ok hu yes
  have b : P.rad v < P.r/5 := Split.within ok hv yes'
  linarith [g.tri u hu v hv,g.pos]

theorem strict {rep} (g : P.Geometry Z)
    (ok : (P.assemble W w rep).Ready (↑Z)) {τ : ℚ} (le : P.r ≤ τ)
    (far : ∃ u ∈ Z, ∃ v ∈ Z, τ ≤ P.d u v) :
    ∃ v ∈ Z, (P.assemble W w rep).choose v = false := by
  by_contra! h
  obtain ⟨u,hu,v,hv,b⟩ := far
  exact (le.trans b).not_gt (diameter g ok hu hv
    (Bool.eq_true_of_not_eq_false (h u hu)) (Bool.eq_true_of_not_eq_false (h v hv)))

end Pivot
end Polylog.Windows

