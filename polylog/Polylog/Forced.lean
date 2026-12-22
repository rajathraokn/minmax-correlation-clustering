import Polylog.Peel

/-! Local split for a fixed registered pivot. The mode function is
constant on each exceptional piece inside the pivot ball. A forced
piece has diameter at most r/65536. -/
namespace Polylog.Windows
variable {V I C : Type}

inductive Mode where
  | inside
  | outside
  | free
  deriving DecidableEq

structure Split (W : Windows V I) (C : Type) where
  w : List (I × ℕ)
  rep : I × ℕ → V → V
  exceptional : V → Prop
  cls : V → C
  mode : V → Mode
  radius : V → ℚ
  r : ℚ
  d : V → V → ℚ
  t : V → V → ℚ

namespace Split
variable {W : Windows V I} (A : Split W C)

def choose (v : V) : Bool :=
  if A.radius v < A.r/4 then
    match A.mode v with
    | .inside => true
    | .outside => false
    | .free => W.peel A.w A.rep v
  else false

structure Ready (Z : Set V) : Prop where
  positive : 0 < A.r
  radial : ∀ u ∈ Z, ∀ v ∈ Z, |A.radius u-A.radius v| ≤ A.d u v
  rigid : ∀ u ∈ Z, ∀ v ∈ Z, A.radius u < A.r/4 → A.radius v < A.r/4 →
    A.exceptional u → A.exceptional v → A.cls u = A.cls v → A.mode u = A.mode v
  free : ∀ u ∈ Z, ¬A.exceptional u → A.mode u = .free
  near : ∀ u ∈ Z, A.radius u < A.r/4 → A.mode u = .inside →
    A.radius u ≤ A.r/16384 + A.r/65536
  far : ∀ u ∈ Z, A.radius u < A.r/4 → A.mode u = .outside →
    A.r/5-2*(A.r/65536) ≤ A.radius u
  final : ∀ u ∈ Z, A.radius u < A.r/4 → A.mode u = .free →
    A.exceptional u → A.radius u < A.r/5
  lower : ∀ u ∈ Z, ¬A.exceptional u → A.radius u ≤ A.r/8192 →
    ∀ a ∈ A.w, W.y a.1 u < W.left a
  upper : ∀ u ∈ Z, ¬A.exceptional u → A.r/6 ≤ A.radius u → A.radius u < A.r/4 →
    ∃ a ∈ A.w, W.left a + 3*W.width ≤ W.y a.1 u
  small : ∀ a ∈ A.w, ∀ x, W.member A.w x a = true →
    |W.y a.1 x - W.y a.1 (A.rep a x)| ≤ W.width/2
  link : ∀ u ∈ Z, ∀ v ∈ Z, ∀ a ∈ A.w,
    A.r/32 * (W.y a.1 v-W.y a.1 u) ≤ A.t u v

variable {A} {Z : Set V} (h : A.Ready Z)
include h

theorem close_kept {u : V} (hu : u ∈ Z) (reg : ¬A.exceptional u)
    (low : A.radius u ≤ A.r/8192) : A.choose u = true := by
  have b : A.radius u < A.r/4 := by linarith [h.positive]
  simp only [choose,ite_eq_left b,h.free u hu reg]
  exact W.peel_of_below _ _ _ (h.lower _ hu reg low)

theorem remote {u : V} (hu : u ∈ Z) (reg : ¬A.exceptional u)
    (hi : A.r/6 ≤ A.radius u) : A.choose u = false := by
  by_cases b : A.radius u < A.r/4
  · obtain ⟨a,ha,e⟩ := h.upper u hu reg hi b
    have off : W.live A.w u = false := by
      by_contra! on
      have l : W.live A.w u = true := Bool.eq_true_of_not_eq_false on
      have fact := of_decide_eq_true (List.all_eq_true.mp l a ha)
      exact e.not_gt fact
    simp [choose,b,h.free u hu reg,peel,off]
  · simp [choose,b]

theorem within {u : V} (hu : u ∈ Z) (yes : A.choose u = true) :
    A.radius u < A.r/5 := by
  by_cases ex : A.exceptional u
  · have b : A.radius u < A.r/4 := by
      by_contra no
      simp [choose,no] at yes
    cases m : A.mode u with
    | inside => linarith [h.near u hu b m,h.positive]
    | outside => simp [choose,b,m] at yes
    | free => exact h.final _ hu b m ex
  · by_contra! bad
    have := remote h hu ex (by linarith [h.positive])
    simp [this] at yes

theorem detailed {u v : V} (hu : u ∈ Z) (hv : v ∈ Z)
    (yes : A.choose u = true) (no : A.choose v = false) :
    A.r/65536 ≤ A.d u v ∨
    (A.exceptional u ∧ A.exceptional v ∧ A.cls u ≠ A.cls v) ∨
    A.r/32*W.width ≤ A.t u v ∨
    A.radius u < A.r/4 ∧ A.radius v < A.r/4 ∧
    A.mode u = .free ∧ A.mode v = .free ∧
    ∃ a ∈ A.w, W.member A.w u a = true ∧ W.member A.w v a = true ∧
      A.rep a u ≠ A.rep a v := by
  by_cases direct : A.r/65536 ≤ A.d u v
  · exact Or.inl direct
  right
  have pos := h.positive
  have low := within h hu yes
  have diff := abs_le.mp (h.radial u hu v hv)
  have bu : A.radius u < A.r/4 := by linarith
  have bv : A.radius v < A.r/4 := by linarith
  have old (eu : A.exceptional u) (ev : A.exceptional v) (ne : A.mode u ≠ A.mode v) :
      A.exceptional u ∧ A.exceptional v ∧ A.cls u ≠ A.cls v :=
    ⟨eu,ev,fun e => ne (h.rigid _ hu _ hv bu bv eu ev e)⟩
  have nu : A.mode u ≠ .outside := by intro e; simp [choose,bu,e] at yes
  have nv : A.mode v ≠ .inside := by intro e; simp [choose,bv,e] at no
  by_cases i : A.mode u = .inside
  · have eu : A.exceptional u := by
      by_contra e
      simp [h.free _ hu e] at i
    have ev : A.exceptional v := by
      by_contra e
      have := close_kept h hv e (by linarith [h.near _ hu bu i])
      simp [this] at no
    exact .inl (old eu ev (by rw [i]; exact Ne.symm nv))
  by_cases o : A.mode v = .outside
  · have ev : A.exceptional v := by
      by_contra e
      simp [h.free _ hv e] at o
    have eu : A.exceptional u := by
      by_contra e
      have := remote h hu e (by linarith [h.far _ hv bv o])
      simp [this] at yes
    exact .inl (old eu ev (by rw [o]; exact nu))
  right
  have fu : A.mode u = .free := by cases e : A.mode u <;> simp_all only [ne_eq,not_true_eq_false]
  have fv : A.mode v = .free := by cases e : A.mode v <;> simp_all only [ne_eq,not_true_eq_false]
  simp only [choose,ite_eq_left bu,fu] at yes
  simp only [choose,ite_eq_left bv,fv] at no
  obtain ⟨a,ha,alt⟩ := W.peel_crossing _ _ _ _ h.small yes no
  rcases alt with gap|child
  · exact .inl ((mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ A.r/32)).trans
      (h.link _ hu _ hv a ha))
  · exact .inr ⟨bu,bv,fu,fv,a,ha,child⟩

theorem crossing {u v : V} (hu : u ∈ Z) (hv : v ∈ Z)
    (yes : A.choose u = true) (no : A.choose v = false) :
    A.r/65536 ≤ A.d u v ∨
    (A.exceptional u ∧ A.exceptional v ∧ A.cls u ≠ A.cls v) ∨
    A.r/32*W.width ≤ A.t u v ∨
    ∃ a ∈ A.w, W.member A.w u a = true ∧ W.member A.w v a = true ∧
      A.rep a u ≠ A.rep a v := by
  rcases detailed h hu hv yes no with d|e|t|⟨_,_,_,_,win⟩
  · exact .inl d
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl t))
  · exact .inr (.inr (.inr win))

end Split
end Polylog.Windows

