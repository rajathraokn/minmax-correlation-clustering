import Polylog.Endpoint

/-! Elimination by branching on one tight inequality or the value
zero. Functions avoid all bookkeeping for substituted coefficients. -/
namespace Polylog.Exact
variable {I : Type}
abbrev Point (I : Type) := I → ℚ
abbrev Row (I : Type) := Point I → ℚ

def shift (x y z : Point I) (t : ℚ) : Point I := fun j => x j + t*(y j-z j)
def Straight (f : Row I) : Prop :=
  ∀ x y z t, f (shift x y z t) = f x + t*(f y-f z)

def Fits (R : List (Row I)) (x : Point I) := ∀ f ∈ R, f x ≤ 0
def blank : Point I := fun _ => 0
variable [DecidableEq I]

def put (i : I) (x : Point I) (t : ℚ) : Point I := fun j => if j = i then t else x j
def slope (i : I) (f : Row I) := f (put i blank 1) - f blank
def pin (i : I) (f : Row I) (x : Point I) :=
  put i x (-(f (put i x 0))/slope i f)

theorem at_put (i : I) {f : Row I} (h : Straight f) (x : Point I) (s : ℚ) :
    f (put i x s) = f (put i x 0) + s*slope i f := by
  have eq : put i x s = shift (put i x 0) (put i blank 1) blank s := by
    funext j
    by_cases hj : j = i <;> simp [shift,put,blank,hj]
  rw [eq,h _ _ _ _,slope]

theorem put_self (i : I) (x : Point I) : put i x (x i) = x := by
  funext j
  by_cases hj : j = i <;> simp [put,hj]

theorem put_put (i : I) (x : Point I) (s t : ℚ) :
    put i (put i x s) t = put i x t := by
  funext j
  by_cases hj : j = i <;> simp [put,hj]

theorem pin_shift (i : I) {f : Row I} (hf : Straight f) (x y z : Point I) (t : ℚ) :
    pin i f (shift x y z t) = shift (pin i f x) (pin i f y) (pin i f z) t := by
  have eq : put i (shift x y z t) 0 = shift (put i x 0) (put i y 0) (put i z 0) t := by
    funext j
    by_cases hj : j = i <;> simp [put,shift,hj]
  funext j
  unfold pin
  rw [eq,hf _ _ _ _]
  by_cases hj : j = i
  · simp only [shift,put,hj,ite_true]
    ring
  · simp only [put,hj,ite_false,shift]

theorem pull {g f : Row I} (hg : Straight g) (i : I) (hf : Straight f) :
    Straight (g ∘ pin i f) := by
  intro x y z t
  simp only [Function.comp_apply,pin_shift i hf,hg _ _ _ _]

def options (R : List (Row I)) : List (Row I) := (fun _ => 0) :: R

omit [DecidableEq I] in
theorem options_straight {R : List (Row I)} (lin : ∀ f ∈ R, Straight f) :
    ∀ f ∈ options R, Straight f := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl|h
  · intro x y z t
    simp
  · exact lin _ h

theorem improve (i : I) (R : List (Row I)) (p : Row I)
    (lin : ∀ f ∈ R, Straight f) (hp : Straight p) (low : (fun y => -p y) ∈ R)
    (x : Point I) (ok : Fits R x) :
    ∃ f ∈ options R, Fits R (pin i f (put i x 0)) ∧ p (pin i f (put i x 0)) ≤ p x := by
  have at_x (f) (hf : Straight f) : f (put i x 0) + x i*slope i f = f x := by
    rw [← at_put i hf,put_self]
  obtain ⟨s,why,good,less⟩ := endpoint R (fun g => g (put i x 0)) (slope i) (x i)
    (slope i p) (fun f hf => (at_x f (lin f hf)).trans_le (ok f hf))
    ⟨_,low,by simp only [slope]; ring⟩
  have branch : ∃ f ∈ options R, pin i f (put i x 0) = put i x s := by
    rcases why with rfl|⟨f,hf,rfl⟩
    · exact ⟨fun _ => 0,List.mem_cons_self ..,by simp [pin,put_put]⟩
    · exact ⟨f,List.mem_cons_of_mem _ hf,by simp only [pin,put_put]⟩
  obtain ⟨f,hf,eq⟩ := branch
  refine ⟨f,hf,?_⟩
  rw [eq]
  constructor
  · intro g hg
    rw [at_put i (lin g hg)]
    exact good g hg
  · rw [at_put i hp]
    exact (add_le_add_right less _).trans_eq (at_x p hp)

end Polylog.Exact
