import CorrelationClustering.AstraUnitBox
import CorrelationClustering.AstraCutSolver

namespace CorrelationClustering.Astra.LP.Face

variable {ι κ : Type*} [DecidableEq ι]

/-- Repeated rows are harmless. Columns enumerate the variables exactly once.
Selected rows occur with both signs so their inequalities force equality. -/
def boxRows (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι) (ks : List κ)
    (s : Finset ι) : UnitBox.Question :=
  let ids := [false,true].product is
  ⟨ids.length,ks.length,Matrix.of (fun i j => paired A s (ids.get i) (ks.get j)),
    fun i => target b s (ids.get i)⟩

theorem box_rows_iff [Fintype κ] (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (is : List ι) (ks : List κ) (hi : ∀ i, i ∈ is) (hk : ∀ j, j ∈ ks)
    (nd : ks.Nodup) (s : Finset ι) (cube : InCube A b) :
    UnitBox.Feasible (boxRows A b is ks s) ↔ Hit A b s := by
  let ids := [false,true].product is
  let e : Fin ks.length ≃ κ := Equiv.ofBijective ks.get
    ⟨List.nodup_iff_injective_get.mp nd,fun j => List.mem_iff_get.mp (hk j)⟩
  have covers (i : Bool × ι) : ∃ k, ids.get k = i := by
    apply List.mem_iff_get.mp
    exact List.mem_product.mpr ⟨by cases i.1 <;> simp,hi _⟩
  have eq (x : κ → ℝ) (i : Bool × ι) :
      (∑ j, (paired A s i (ks.get j) : ℝ) * x (e j)) = value (paired A s) x i :=
    e.sum_comp (fun j => (paired A s i j : ℝ) * x j)
  change (∃ z : Fin ks.length → ℝ,
    (∀ i : Fin ids.length, (∑ j, (paired A s (ids.get i) (ks.get j) : ℝ) * z j) ≤
      (target b s (ids.get i) : ℝ)) ∧ ∀ j, |z j| ≤ 1) ↔ _
  constructor
  · rintro ⟨z,le,_⟩
    refine ⟨fun j => z (e.symm j),(paired_iff A b s _).mp ?_⟩
    intro i
    obtain ⟨k,rfl⟩ := covers i
    rw [← eq]
    simpa only [e.symm_apply_apply] using le k
  · rintro ⟨x,hx⟩
    refine ⟨fun j => x (e j),fun i => ?_,fun j => ?_⟩
    · rw [eq]
      exact (paired_iff A b s x).mpr hx _
    · obtain ⟨pos,le⟩ := cube x hx.1 (e j)
      rwa [abs_of_nonneg pos]

#print axioms box_rows_iff
end CorrelationClustering.Astra.LP.Face

namespace CorrelationClustering.Astra.LP.Face

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

theorem box_decides (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (is : List ι) (ks : List κ) (hi : ∀ i, i ∈ is) (hk : ∀ j, j ∈ ks)
    (nd : ks.Nodup) (cube : InCube A b) :
    Decides A b (fun s => UnitBox.answer (boxRows A b is ks s)) := by
  intro s
  exact (UnitBox.answer_spec _).trans (box_rows_iff A b is ks hi hk nd s cube)

#print axioms box_decides
end CorrelationClustering.Astra.LP.Face

namespace CorrelationClustering.Astra.LP.Face

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def boxSolve (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι) (ks : List κ) :=
  let s := grow (fun t => UnitBox.answer (boxRows A b is ks t)) is ∅
  normal (mask A s) (rhs b s)

/-- Equality of the recovered integer denominator and every numerator,
even when the original system is infeasible. -/
theorem box_solve_eq (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (hM : 1 ≤ M)
    (bound : ∀ i j, |A i j| ≤ M) (cube : InCube A b)
    (oracle : Weak ι κ) (ok : WeakOn A b M oracle)
    (is : List ι) (ks : List κ) (hi : ∀ i, i ∈ is) (hk : ∀ j, j ∈ ks)
    (nd : ks.Nodup) : boxSolve A b is ks = solve A b M oracle is := by
  have same : (fun s => UnitBox.answer (boxRows A b is ks s)) = query A b M oracle := by
    funext s
    rw [Bool.eq_iff_iff,box_decides A b is ks hi hk nd cube s,query_spec A b M hM bound cube oracle ok s]
  unfold boxSolve solve
  rw [same]

#print axioms box_solve_eq
end CorrelationClustering.Astra.LP.Face
