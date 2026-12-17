import CorrelationClustering.AstraEliminate

namespace CorrelationClustering.Astra.LP.Elim
open Matrix
variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- Replacing one column of L by a column of L*T multiplies its
determinant by the corresponding coordinate in T. -/
theorem replace_det (L T : Mat κ) (i k : κ) :
    (L.updateCol i (fun j => (L*T) j k)).det = T i k * L.det := by
  simpa only [smul_eq_mul,Matrix.mul_apply,mul_comm (T _ k)] using
    det_updateCol_sum L i (fun j => T j k)

theorem restore (T : Mat κ) (i : κ) (nz : T i i ≠ 0) :
    (1 : Mat κ).updateCol i (fun j => T j i) * clearCol T i = T := by
  let e : κ → ℚ := Pi.single i 1
  let v : κ → ℚ := fun j => T j i - (1 : Mat κ) j i
  have eq : (1 : Mat κ).updateCol i (fun j => T j i) =
      1 + replicateCol Unit v * replicateRow Unit e := by
    ext j k
    by_cases h : k = i
    · subst k; simp [v,e,mul_apply]
    · simp [v,e,mul_apply,h,Pi.single_apply]
  rw [eq,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,← replicateRow_vecMul]
  ext j k
  simp [v,e,mul_apply,clearCol,weights]
  field_simp
  ring

theorem replace_mul (L T : Mat κ) (i : κ) (nz : T i i ≠ 0) :
    L.updateCol i (fun j => (L*T) j i) * clearCol T i = L*T := by
  have eq : L.updateCol i (fun j => (L*T) j i) =
      L * (1 : Mat κ).updateCol i (fun j => T j i) := by
    rw [mul_updateCol,Matrix.mul_one]
    rfl
  rw [eq,Matrix.mul_assoc,restore T i nz]

/-- L consists of original columns or permuted unit vectors. T stores
coordinates in this basis. Only unprocessed rows have to agree with R. -/
structure BasisInv (P : ℚ → Prop) (A R L T : Mat κ) : Prop where
  bound : ∀ j k, P (L j k)
  nz : L.det ≠ 0
  repr : L*T = A
  rows : ∀ k, Fixed R k ∨ T k = R k
  volume : L.det * R.det = A.det

variable {P : ℚ → Prop} {A R L T : Mat κ}

theorem init_inv (A : Mat κ) (h0 : P 0) (h1 : P 1) : BasisInv P A A 1 A := by
  refine ⟨?_,by simp,by simp,fun _ => Or.inr rfl,by simp⟩
  intro j k
  rw [Matrix.one_apply]
  split <;> assumption

theorem BasisInv.swap (h : BasisInv P A R L T) (i j : κ) (hit : R j i ≠ 0) :
    BasisInv P A (exchange R i j) (L.submatrix id (Equiv.swap i j)) (exchange T i j) := by
  by_cases e : i = j
  · subst j; simpa [exchange] using h
  have sign : (L.submatrix id (Equiv.swap i j)).det = -L.det := by
    rw [det_permute',Equiv.Perm.sign_swap e]; simp
  refine ⟨fun a b => h.bound a _,by rw [sign]; exact neg_ne_zero.mpr h.nz,?_,?_,?_⟩
  · rw [exchange,submatrix_mul_equiv,submatrix_id_id,h.repr]
  · intro k
    rcases h.rows (Equiv.swap i j k) with fixed|same
    · have a : Equiv.swap i j k ≠ i := by
        intro he
        rw [he] at fixed
        exact hit ((fixed.2 j).trans (one_apply_ne (Ne.symm e)))
      have b : Equiv.swap i j k ≠ j := by
        intro he
        rw [he] at fixed
        exact hit ((fixed.1 i).trans (one_apply_ne (Ne.symm e)))
      have stay : k = Equiv.swap i j k := by
        simpa using Equiv.swap_apply_of_ne_of_ne a b
      rw [← stay] at a fixed
      exact Or.inl (keep_exchange R i j k hit a fixed)
    · exact Or.inr same
  · rw [sign,exchange,det_permute,Equiv.Perm.sign_swap e]
    simpa using h.volume

omit [Fintype κ] in
theorem sweep_fixed (R : Mat κ) (i : κ) (fixed : Fixed R i) (nz : R i i ≠ 0) :
    sweep R i = R := by
  ext j k
  rw [sweep_apply _ _ nz]
  split
  · subst j; exact (fixed.1 k).symm
  · simp [clearCol,weights,fixed.2]

theorem BasisInv.step (h : BasisInv P A R L T) (small : ∀ j k, P (A j k))
    (i : κ) (nz : R i i ≠ 0) : ∃ U V, BasisInv P A (sweep R i) U V := by
  rcases h.rows i with fixed|row
  · rw [sweep_fixed R i fixed nz]; exact ⟨L,T,h⟩
  have tn : T i i ≠ 0 := by rwa [row]
  refine ⟨L.updateCol i (fun j => (L*T) j i),clearCol T i,?_,?_,
    (replace_mul L T i tn).trans h.repr,?_,?_⟩
  · intro j k
    by_cases e : k = i
    · subst k; rw [updateCol_self,h.repr]; exact small _ _
    · rw [updateCol_ne e]; exact h.bound _ _
  · rw [replace_det]; exact mul_ne_zero tn h.nz
  · intro k
    by_cases e : k = i
    · subst k; exact Or.inl (fixed_sweep R i nz)
    rcases h.rows k with fixed|same
    · exact Or.inl (keep_sweep R i k nz e fixed)
    · right
      funext j
      rw [sweep_apply R i nz,if_neg e]
      simp only [clearCol,of_apply,weights,same,row]
  · rw [replace_det,row,mul_comm (R i i),mul_assoc,det_sweep _ _ nz,h.volume]

#print axioms replace_mul
#print axioms BasisInv.step
end CorrelationClustering.Astra.LP.Elim
