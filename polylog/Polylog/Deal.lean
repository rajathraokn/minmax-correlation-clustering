import Polylog.Loop

/-! Interpretation of one scheduled pivot. The deposit depends only
on the selected windows. All child computations run after the deposit. -/
namespace Polylog.Fund
open Finset Windows Shared
variable {V I : Type} [DecidableEq V]

/-- Every charge except a descent to a new child is already covered. -/
structure Source (P : Plan V) (s : State V) (Z : Finset V) (Q : Pivot V) (w : ℚ) : Prop where
  direct : ∀ u ∈ Z, ∀ v ∈ Z, Q.r/65536 ≤ Q.d u v → Paid P s u v
  shared : ∀ u ∈ Z, ∀ v ∈ Z, Q.r/32*w ≤ Q.t u v → Paid P s u v
  old : ∀ u ∈ Z, ∀ v ∈ Z, Q.exc u = true → Q.exc v = true → Q.old u ≠ Q.old v →
    Paid P s u v

variable {P : Plan V} {s t : State V} {a b : V → ℕ} {Z U : Finset V}
    {Q : Pivot V} {W : Windows V I} {w : List (I × ℕ)} {τ : ℚ}

omit [DecidableEq V] in
theorem Source.grow {width : ℚ} (h : Source P s U Q width)
    (sub : Z ⊆ U) (le : s.score ≤ t.score) : Source P t Z Q width :=
  ⟨fun _ hu _ hv c => (h.direct _ (sub hu) _ (sub hv) c).grow le,
   fun _ hu _ hv c => (h.shared _ (sub hu) _ (sub hv) c).grow le,
   fun _ hu _ hv x y c => (h.old _ (sub hu) _ (sub hv) x y c).grow le⟩

def deal [DecidableEq I] (order : List V) (Q : Pivot V) (W : Windows V I)
    (Z : Finset V) (w : List (I × ℕ)) (job : I × ℕ → Task V) (s : State V) :=
  let z := batch job w (post Q W Z w s)
  let f := fun i => rep order (Q.child W w Z i) (z.1 i)
  (Q.side W w Z f, z.2)

theorem deal_spec [DecidableEq I] {order : List V} {job : I × ℕ → Task V}
    {e : I → Matrix V}
    (h : Good P s (a + reserve Z 1) b)
    (all : ∀ u ∈ Z, u ∈ order)
    (source : Source P s Z Q W.width) (center : Q.center ∈ Z)
    (bank : (s.book.post (Q.pool Z) (Q.book W) w).Within P.G.verts P.R)
    (member : ∀ i ∈ w, ∀ v, v ∈ Q.child W w Z i ↔
      v ∈ Q.pool Z ∧ (Q.book W).member w v i = true)
    (jobs : ∀ i ∈ w, Contract P (job i) (fees Q W Z w P.R i)
      (Q.child W w Z i) (e i.1) (W.width/4))
    (resolve : ∀ f : I × ℕ → V → V, (∀ i ∈ w, ∀ v ∈ Q.child W w Z i,
      f i v ∈ Q.child W w Z i ∧ e i.1 v (f i v) < W.width/4) →
      Q.Outcome W w Z f τ) :
    Round P a b Z Q.d τ s (deal order Q W Z w job s) := by
  let z := batch job w (post Q W Z w s)
  let f := fun i => rep order (Q.child W w Z i) (z.1 i)
  obtain ⟨good,inc,part⟩ := batch_spec (d := fun i => e i.1) (τ := fun _ => W.width/4)
    jobs (deposit h bank member)
  have reps (i) (hi : i ∈ w) := (part i hi).representatives
    (order := order) (fun u hu => all u (mem_filter.mp hu).1)
  have out := resolve f (fun i hi => (reps i hi).1)
  have le : s.score ≤ z.2.score := inc
  refine ⟨⟨_,center,out.center⟩,good.weaken ?_ le_rfl,le,out.diameter,?_⟩
  · intro u
    exact Nat.add_le_add_left (release out u) _
  · intro u hu v hv yes no
    rcases out.crossing u hu v hv yes no with d|⟨x,y,d⟩|q|⟨i,hi,x,y,diff⟩
    · exact (source.direct _ hu _ hv d).grow le
    · exact (source.old _ hu _ hv x y d).grow le
    · exact (source.shared _ hu _ hv q).grow le
    · exact (reps i hi).2 u x v y diff

end Polylog.Fund

