import Polylog.Tangents

namespace Polylog.Shared.LP
open Finset Grid
variable {V I : Type}

structure Minimum (L : Rows V) (p : Aff V) (z : Memory V) : Prop where
  mem : sat z L
  best : ∀ w, sat w L → Aff.eval z p ≤ Aff.eval w p

namespace Model
variable [DecidableEq I] {D : Model V I} {K : Set (I → ℚ)}
    (p : Projects D.active K D.rows D.value)
include p

theorem represent {m : ℕ} {y r : I → ℚ} (hy : y ∈ K) (hr : Above D.active m y r) :
    ∃ z, sat z (D.build m) ∧ Aff.eval z D.price = ∑ i ∈ D.active, r i := by
  obtain ⟨x,hx,agree⟩ := p.lift y hy
  refine ⟨D.fill x r,?_,?_⟩
  · rw [sat_iff,data_eq]
    refine ⟨hx,?_⟩
    intro i hi
    rw [point,data_eq,agree i hi,D.slack_eq _ _ hi]
    exact hr i hi
  · rw [objective]
    exact sum_congr rfl fun _ hi => D.slack_eq _ _ hi

theorem recover {m : ℕ} {z : Memory V} (sol : Minimum (D.build m) D.price z) :
    Opt D.active m K (fun _ => 0) (D.point z) (D.slack z) := by
  obtain ⟨base,above⟩ := (D.sat_iff z m).mp sol.mem
  have good := p.read _ base
  refine ⟨good,p.box _ good,above,?_⟩
  intro y hy r hr
  obtain ⟨w,ok,eq⟩ := represent p hy hr
  have best := sol.best _ ok
  rw [eq,objective] at best
  simpa [dot] using best

theorem feasibility (m : ℕ) : K.Nonempty ↔ ∃ z, sat z (D.build m) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,_⟩ := represent p (m := m) (r := fun i => (y i)^2) hy
      (fun _ _ _ _ => Grid.upper ..)
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,p.read _ ((D.sat_iff _ _).mp hz).1⟩

end Model

/-- Include a tautological row so that the matrix decoder also
remembers objective variables absent from the constraints. -/
def retainPrice (L : Rows V) (p : Aff V) := L ++ leRow p p
variable [DecidableEq V] (L : Rows V) (p : Aff V)

def amount (x : ↥(columns (retainPrice L p)) → ℚ) :=
  ∑ v : ↥(columns (retainPrice L p)), coefficient v.val p.terms*x v

theorem amount_eq (z : Memory V) :
    Aff.eval z p = p.constant + amount L p (fun v => read z v.val) := by
  have sub (a) (ha : a ∈ p.terms) : a.2 ∈ columns (retainPrice L p) := by
    refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p.sub p,?_,
      List.mem_map.mpr ⟨a,List.mem_append.mpr (Or.inl ha),rfl⟩⟩)
    exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
  rw [Aff.eval,collect_linear z _ _ sub,← sum_attach,attach_eq_univ]
  rfl

structure MatrixMin (x : ↥(columns (retainPrice L p)) → ℚ) : Prop where
  feasible : LP.feasible (retainPrice L p) x
  best : ∀ y, LP.feasible (retainPrice L p) y → amount L p x ≤ amount L p y

theorem minimum_of_matrix {x : ↥(columns (retainPrice L p)) → ℚ} (h : MatrixMin L p x) :
    Minimum L p (decode (retainPrice L p) x) := by
  have eq : (fun v : ↥(columns (retainPrice L p)) =>
      read (decode (retainPrice L p) x) v.val) = x := by
    funext v
    obtain ⟨a,ha⟩ := v
    cases a <;> simp only [read,decode,dite_eq_left ha]
  have ok := (agrees (retainPrice L p) (decode (retainPrice L p) x)).mpr
    (by rw [eq]; exact h.feasible)
  refine ⟨((sat_append ..).mp ok).1,?_⟩
  intro w hw
  rw [amount_eq L p,amount_eq L p w,eq]
  apply add_le_add_right
  exact h.best _ ((agrees ..).mp ((sat_append ..).mpr ⟨hw,(sat_le ..).mpr le_rfl⟩))

end Polylog.Shared.LP
