import CorrelationClustering.AstraRows

namespace CorrelationClustering.Astra.LP
variable {V : Type*} [DecidableEq V]

def quad (vs : List V) (f : V → V → V → V → List (Row V)) :=
  vs.flatMap fun a => vs.flatMap fun b => vs.flatMap fun c => vs.flatMap (f a b c)

/-- Sparse inequality list for a fixed integer budget. Level r has no
outgoing consistency or budget constraints. -/
def rows (vs : List V) (pos neg : V → Finset V) (B r : ℕ) : List (Row V) :=
  vs.flatMap (top vs pos neg B) ++ (words vs r).flatMap fun h =>
    quad vs (geometry vs h) ++
      if h.length < r then quad vs (advance vs pos B h) else []

structure Conditions (w : Col V → ℝ) (pos neg : V → Finset V) (B r : ℕ) : Prop where
  geom : ∀ h : History V, h.length ≤ r → Geom w h
  base : ∀ x, ∑ y ∈ pos x, w ([],x,y,x,y) ≤ B
  negative : ∀ x, ∑ y ∈ neg x, (1 - w ([],x,y,x,y)) ≤ B
  upper : ∀ x y, w ([],x,y,x,y) ≤ 1
  next : ∀ h : History V, h.length < r → ∀ a b x y,
    w (s(a,b)::h,x,y,x,y) = w (h,x,y,a,b)
  joint : ∀ h : History V, h.length < r → ∀ a b x,
    ∑ y ∈ pos x, w (h,x,y,a,b) ≤ B * w (h,a,b,a,b)

omit [DecidableEq V] in
theorem quad_iff (w : Col V → ℝ) {vs : List V} (all : ∀ x, x ∈ vs)
    (f : V → V → V → V → List (Row V)) :
    Holds w (quad vs f) ↔ ∀ a b c d, Holds w (f a b c d) := by
  simp [quad,all]

theorem rows_iff (w : Col V → ℝ) {vs : List V} (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (pos neg : V → Finset V) (B r : ℕ) :
    Holds w (rows vs pos neg B r) ↔ Conditions w pos neg B r := by
  simp only [rows,holds_append,holds_flat,top_iff w all nd,words_spec all,quad_iff w all,
    geometry_iff w all,all,forall_const]
  constructor
  · rintro ⟨t,u⟩
    refine ⟨fun h len => (u h len).1,fun x => (t x).1,fun x => (t x).2.1,fun x => (t x).2.2,?_,?_⟩
    · intro h len a b x y
      have q := (u h len.le).2
      rw [if_pos len,quad_iff w all] at q
      exact ((advance_iff w all nd _ _ _ _ _ _ _).mp (q a b x y)).1
    · intro h len a b x
      have q := (u h len.le).2
      rw [if_pos len,quad_iff w all] at q
      exact ((advance_iff w all nd _ _ _ _ _ _ _).mp (q a b x x)).2
  · intro p
    refine ⟨fun x => ⟨p.base x,p.negative x,p.upper x⟩,fun h len => ⟨p.geom h len,?_⟩⟩
    split
    next short =>
      rw [quad_iff w all]
      exact fun a b x y => (advance_iff w all nd _ _ _ _ _ _ _).mpr
        ⟨p.next h short a b x y,p.joint h short a b x⟩
    next => simp [Holds]

/-- Every variable agrees with the supplied assignment through depth r. -/
def Realizes (J : Moments V) (w : Col V → ℝ) (r : ℕ) : Prop :=
  ∀ h : History V, h.length ≤ r → ∀ a b c d, (J h).S a b c d = w (h,a,b,c,d)

omit [DecidableEq V] in
theorem realizes_iff (w : Col V → ℝ) (pos neg : V → Finset V) (B r : ℕ) :
    Conditions w pos neg B r ↔ ∃ J : Moments V, Realizes J w r ∧ Valid J pos B r ∧
      (∀ a b, (J []).sep a b ≤ 1) ∧ (∀ x, ∑ y ∈ neg x, (1 - (J []).sep x y) ≤ B) := by
  have zero : ([] : History V).length ≤ r := Nat.zero_le _
  constructor
  · intro p
    let J : Moments V := fun h => if le : h.length ≤ r then (p.geom h le).law else blank V
    have eq : Realizes J w r := by
      intro h le a b c d
      simp only [J,dif_pos le,Geom.law]
    refine ⟨J,eq,⟨?_,?_,?_⟩,?_,?_⟩
    · intro x; simpa only [JointSep.sep,eq [] zero] using p.base x
    · intro h short a b x y
      rw [JointSep.sep,eq _ (show (s(a,b)::h).length ≤ r from short),eq h short.le]
      exact p.next h short a b x y
    · intro h short a b x
      simpa only [JointSep.sep,eq h short.le] using p.joint h short a b x
    · intro a b; simpa only [JointSep.sep,eq [] zero] using p.upper a b
    · intro x; simpa only [JointSep.sep,eq [] zero] using p.negative x
  · rintro ⟨J,eq,ok,upper,negative⟩
    constructor
    · intro h le a b c d
      simp only [← eq h le]
      exact ⟨(J h).nonneg _ _ _ _,((J h).swap _ _ _ _).le,((J h).symm _ _ _ _).le,
        ((J h).self_zero _ _ _).le,(J h).le_sep _ _ _ _,fun z => (J h).tri a z b c d⟩
    · intro x; simpa only [JointSep.sep,eq [] zero] using ok.base x
    · intro x; simpa only [JointSep.sep,eq [] zero] using negative x
    · intro a b; simpa only [JointSep.sep,eq [] zero] using upper a b
    · intro h short a b x y
      simpa only [JointSep.sep,eq _ (show (s(a,b)::h).length ≤ r from short),eq h short.le]
        using ok.next h short a b x y
    · intro h short a b x
      simpa only [JointSep.sep,eq h short.le] using ok.joint h short a b x

#print axioms rows_iff
#print axioms realizes_iff
end CorrelationClustering.Astra.LP
