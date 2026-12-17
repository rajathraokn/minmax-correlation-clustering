import CorrelationClustering.AstraActive
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.GCongr

namespace CorrelationClustering.Astra.LP
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private theorem det_bound (M : Matrix κ κ ℤ) (L : ℕ) (bound : ∀ i j, |M i j| ≤ L) :
    |M.det| ≤ (Fintype.card κ).factorial * (L : ℤ)^Fintype.card κ := by
  rw [Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have sign (s : Equiv.Perm κ) : |(Equiv.Perm.sign s : ℤ)| = 1 := by
    rw [← Int.natCast_natAbs,Int.units_natAbs]; rfl
  calc
    _ ≤ ∑ _s : Equiv.Perm κ, ∏ _i : κ, (L : ℤ) := by
      apply Finset.sum_le_sum
      intro s _
      rw [Int.cast_id,abs_mul,sign,one_mul,Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => bound _ _)
    _ = _ := by simp [Fintype.card_perm]

omit [Fintype κ] [DecidableEq κ] in
private theorem gram_bound (A : Matrix ι κ ℤ) (M : ℕ) (bound : ∀ i j, |A i j| ≤ M)
    (i j : κ) : |(Aᵀ * A) i j| ≤ (↑(Fintype.card ι * M^2 : ℕ) : ℤ) := by
  rw [Matrix.mul_apply]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _k : ι, (M : ℤ)^2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,Matrix.transpose_apply,sq]
      exact mul_le_mul (bound k i) (bound k j) (abs_nonneg _) (by positivity)
    _ = _ := by simp

/-- Use all active equations at once. The Gram matrix is integral and
invertible, even if the original feasible region has empty interior. -/
theorem gram_denominator (A : Matrix ι κ ℤ) (b : ι → ℤ) (x : κ → ℝ)
    (M : ℕ) (bound : ∀ i j, |A i j| ≤ M)
    (sol : A.map (Int.castRingHom ℝ) *ᵥ x = (Int.castRingHom ℝ) ∘ b)
    (inj : ∀ v : κ → ℝ, A.map (Int.castRingHom ℝ) *ᵥ v = 0 → v = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card κ).factorial *
      (Fintype.card ι * M^2)^Fintype.card κ ∧ ∀ j, ∃ z : ℤ, (D : ℝ) * x j = z := by
  let f := Int.castRingHom ℝ
  let G := Aᵀ * A
  let c := Aᵀ *ᵥ b
  have mapG : G.map f = (A.map f)ᵀ * A.map f := by unfold G; rw [Matrix.map_mul]; rfl
  have nonsing : G.det ≠ 0 := by
    intro e
    have zero : (G.map f).det = 0 := (f.map_det G).symm.trans (by rw [e,map_zero])
    obtain ⟨v,hv,null⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
    have mem : v ∈ LinearMap.ker (G.map f).mulVecLin := null
    rw [mapG,Matrix.ker_mulVecLin_transpose_mul_self] at mem
    exact hv (inj v mem)
  have sys : G.map f *ᵥ x = f ∘ c := by
    rw [mapG,← Matrix.mulVec_mulVec,sol]
    funext j
    exact (f.map_mulVec Aᵀ b j).symm
  have num (j : κ) : (G.det : ℝ) * x j = ((G.adjugate *ᵥ c) j : ℤ) := by
    have adj : G.adjugate.map f = (G.map f).adjugate := f.map_adjugate G
    have eqdet : (G.map f).det = (G.det : ℝ) := (f.map_det G).symm
    change _ = f ((G.adjugate *ᵥ c) j)
    rw [f.map_mulVec,adj,← sys,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec_assoc,Matrix.one_mulVec,eqdet]
    rfl
  refine ⟨G.det.natAbs,Int.natAbs_pos.mpr nonsing,?_,?_⟩
  · have h := det_bound G _ (gram_bound A M bound)
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  · intro j
    rw [Int.cast_natAbs]
    rcases abs_choice G.det with e | e
    · exact ⟨_,by rw [e]; exact num j⟩
    · refine ⟨-((G.adjugate *ᵥ c) j),?_⟩
      rw [e,Int.cast_neg,Int.cast_neg,neg_mul,num]

/-- At each vertex of an integer LP there is one bounded common
denominator for all coordinates. Inactive rows are replaced by zeros. -/
theorem vertex_denominator (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (M : ℕ) (bound : ∀ i j, |A i j| ≤ M) (x : κ → ℝ)
    (vertex : x ∈ {y | ∀ i, (A.map (Int.castRingHom ℝ) *ᵥ y) i ≤ b i}.extremePoints ℝ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card κ).factorial *
      (Fintype.card ι * M^2)^Fintype.card κ ∧ ∀ j, ∃ z : ℤ, (D : ℝ) * x j = z := by
  classical
  let f := Int.castRingHom ℝ
  let tight := fun i => (A.map f *ᵥ x) i = (b i : ℝ)
  let T : Matrix ι κ ℤ := Matrix.of fun i j => if tight i then A i j else 0
  let c := fun i => if tight i then b i else 0
  have row (v : κ → ℝ) (i) :
      (T.map f *ᵥ v) i = if tight i then (A.map f *ᵥ v) i else 0 := by
    by_cases h : tight i <;> simp [Matrix.mulVec,dotProduct,T,h]
  apply gram_denominator T c x M
  · intro i j
    by_cases h : tight i
    · simpa [T,h] using bound i j
    · simp [T,h]
  · funext i
    rw [row]
    by_cases h : tight i
    · simpa [c,h] using (show (A.map f *ᵥ x) i = (b i : ℝ) from h)
    · simp [c,h]
  · intro v null
    let L (i : ι) := (LinearMap.proj i).comp (A.map f).mulVecLin
    apply active_kernel L (fun i => (b i : ℝ)) vertex v
    intro i hi
    have hv := congrFun null i
    change tight i at hi
    rw [row,if_pos hi] at hv
    exact hv

/-- A nonempty integer system contained in the unit cube has a small
rational witness. The same denominator works for every coordinate. -/
theorem cube_witness (A : Matrix ι κ ℤ) (b : ι → ℤ)
    (M : ℕ) (bound : ∀ i j, |A i j| ≤ M)
    (hit : ∃ x, ∀ i, (A.map (Int.castRingHom ℝ) *ᵥ x) i ≤ b i)
    (cube : ∀ x, (∀ i, (A.map (Int.castRingHom ℝ) *ᵥ x) i ≤ b i) → ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ (D : ℕ) (a : κ → ℕ), 0 < D ∧ D ≤ (Fintype.card κ).factorial *
      (Fintype.card ι * M^2)^Fintype.card κ ∧ (∀ j, a j ≤ D) ∧
      ∀ i, (A.map (Int.castRingHom ℝ) *ᵥ (fun j => a j / (D : ℝ))) i ≤ b i := by
  let S := {y | ∀ i, (A.map (Int.castRingHom ℝ) *ᵥ y) i ≤ b i}
  have closed : IsClosed S := by
    unfold S
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  have compact : IsCompact S := by
    apply (isCompact_Icc (a := (0 : κ → ℝ)) (b := 1)).of_isClosed_subset closed
    exact fun x hx => ⟨fun j => (cube x hx j).1,fun j => (cube x hx j).2⟩
  obtain ⟨x,vertex⟩ := compact.extremePoints_nonempty hit
  obtain ⟨D,hd,le,num⟩ := vertex_denominator A b M bound x vertex
  choose z hz using num
  have spec (j : κ) : (z j).toNat ≤ D ∧ ((z j).toNat : ℝ) / D = x j := by
    obtain ⟨lo,up⟩ := cube x vertex.1 j
    have nonneg : 0 ≤ z j := by
      exact_mod_cast (show (0 : ℝ) ≤ z j by rw [← hz]; positivity)
    have cast : ((z j).toNat : ℝ) = (z j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg nonneg
    constructor
    · exact_mod_cast (show ((z j).toNat : ℝ) ≤ D by
        rw [cast,← hz]; exact mul_le_of_le_one_right (by positivity) up)
    · rw [cast,← hz,mul_div_cancel_left₀ _ (by positivity)]
  refine ⟨D,fun j => (z j).toNat,hd,le,fun j => (spec j).1,?_⟩
  have eq : (fun j => ((z j).toNat : ℝ) / D) = x := funext fun j => (spec j).2
  rw [eq]
  exact vertex.1

#print axioms vertex_denominator
#print axioms cube_witness
end CorrelationClustering.Astra.LP
