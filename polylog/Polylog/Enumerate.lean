import Polylog.Pin
import Mathlib.Data.List.MinMax

/-! A finite reference solver. The candidate list is exponential.
This removes the need to assume existence of rational optimizers.
Time bounds need a different implementation of the same interface. -/
namespace Polylog.Exact
variable {I : Type} [DecidableEq I]

def visit : List I → List (Row I) → List (Point I)
  | [], _ => [blank]
  | i :: l, R => (options R).flatMap fun f =>
      (visit l (R.map fun g => g ∘ pin i f)).map (pin i f)

theorem dominates (l : List I) (R : List (Row I)) (p : Row I)
    (lin : ∀ f ∈ R, Straight f) (hp : Straight p) (low : (fun y => -p y) ∈ R)
    (x : Point I) (ok : Fits R x) (supp : ∀ j ∉ l, x j = 0) :
    ∃ z ∈ visit l R, Fits R z ∧ p z ≤ p x := by
  induction l generalizing R p x with
  | nil =>
    have eq : x = blank := funext fun j => supp j (by simp)
    exact ⟨x,by rw [eq]; exact List.mem_cons_self ..,ok,le_rfl⟩
  | cons i l ih =>
    obtain ⟨f,hf,good,less⟩ := improve i R p lin hp low x ok
    have h := options_straight lin f hf
    let B := R.map fun g => g ∘ pin i f
    have linear : ∀ g ∈ B, Straight g := by
      intro g hg
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
      exact pull (lin a ha) i h
    have eq (y : Point I) : Fits B y ↔ Fits R (pin i f y) := by
      simp only [Fits,B,List.forall_mem_map,Function.comp_apply]
    have use : ∀ j ∉ l, put i x 0 j = 0 := by
      intro j hj
      by_cases ji : j = i
      · simp [put,ji]
      · simp [put,ji,supp j (by simp [ji,hj])]
    obtain ⟨y,hy,yes,le⟩ := ih B (p ∘ pin i f) linear (pull hp i h)
      (List.mem_map.mpr ⟨_,low,rfl⟩) (put i x 0) ((eq _).mpr good) use
    refine ⟨pin i f y,?_,(eq _).mp yes,le.trans less⟩
    rw [visit]
    exact List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨_,hy,rfl⟩⟩

def trials (l : List I) (R : List (Row I)) (p : Row I) :=
  (visit l ((fun y => -p y) :: R)).filter fun x => R.all fun f => decide (f x ≤ 0)

def solve (l : List I) (R : List (Row I)) (p : Row I) :=
  (trials l R p).argmin p

def Answer (R : List (Row I)) (p : Row I) : Option (Point I) → Prop
  | none => ∀ y, ¬Fits R y
  | some x => Fits R x ∧ ∀ y, Fits R y → p x ≤ p y

theorem solve_spec (l : List I) (R : List (Row I)) (p : Row I)
    (all : ∀ i, i ∈ l) (lin : ∀ f ∈ R, Straight f) (hp : Straight p)
    (nn : ∀ x, Fits R x → 0 ≤ p x) : Answer R p (solve l R p) := by
  let L : List (Row I) := (fun y => -p y) :: R
  have linear : ∀ f ∈ L, Straight f := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|h
    · intro x y z t
      simp only [hp _ _ _ _]
      ring
    · exact lin f h
  have eq (x) : x ∈ trials l R p ↔ x ∈ visit l L ∧ Fits R x := by
    simp only [trials,List.mem_filter,List.all_eq_true,decide_eq_true_eq,L,Fits]
  have cover (x) (hx : Fits R x) : ∃ z ∈ trials l R p, p z ≤ p x := by
    have ok : Fits L x := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl|h
      · exact neg_nonpos.mpr (nn _ hx)
      · exact hx _ h
    obtain ⟨z,hz,h,le⟩ := dominates l L p linear hp (List.mem_cons_self ..) x ok
      (fun j hj => False.elim (hj (all j)))
    exact ⟨z,(eq _).mpr ⟨hz,fun _ hf => h _ (List.mem_cons_of_mem _ hf)⟩,le⟩
  unfold solve
  cases h : (trials l R p).argmin p with
  | none =>
    intro x hx
    obtain ⟨z,hz,_⟩ := cover x hx
    rw [List.argmin_eq_none.mp h] at hz
    simp at hz
  | some x =>
    have mem : x ∈ (trials l R p).argmin p := h
    refine ⟨((eq _).mp (List.argmin_mem mem)).2,?_⟩
    intro y hy
    obtain ⟨z,hz,le⟩ := cover y hy
    exact (List.le_of_mem_argmin hz mem).trans le

end Polylog.Exact
