import CorrelationClustering.AstraBoxHistory

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

theorem chosen_end (is : List ι) (bits : List Bool) (len : bits.length = is.length) :
    chosen is (bits ++ [true]) = chosen is bits := by
  induction is generalizing bits with
  | nil => simp [chosen]
  | cons i is ih =>
    cases bits with
    | nil => simp at len
    | cons b bits => simp [chosen,ih bits (Nat.succ.inj len)]

#print axioms chosen_end
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

noncomputable def lastSystem (p : Policy) (m : ℕ) := propose p (decisions p m [])

/-- After the last scan the extra proposal bit lies beyond every row. -/
theorem policy_final (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι) (ks : List κ) :
    lastSystem (policy A b is ks) is.length =
      boxRows A b is ks (grow (fun t => answer (boxRows A b is ks t)) is ∅) := by
  unfold lastSystem
  rw [policy_signed,List.reverse_cons,chosen_end _ _ (by simp [decisions_length]),
    (policy_history A b is ks).2,(box_run (boxRows A b is ks) is ∅).1]

#print axioms policy_final
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

theorem final_feasible [Fintype κ] (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι) (ks : List κ)
    (hi : ∀ i, i ∈ is) (hk : ∀ j, j ∈ ks) (nd : ks.Nodup) (cube : InCube A b) :
    Feasible (lastSystem (policy A b is ks) is.length) ↔ Hit A b ∅ := by
  rw [policy_final,box_rows_iff A b is ks hi hk nd _ cube]
  constructor
  · rintro ⟨x,rows,_⟩
    exact ⟨x,rows,by simp⟩
  · intro h
    exact (maximal A b _ (box_decides A b is ks hi hk nd cube) is hi h).1

#print axioms final_feasible
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP.Face Exec
variable {ι κ : Type*} [DecidableEq ι]

open Matrix

def Agrees (q : Question) (ks : List κ) (out : ℕ × (κ → ℕ)) :=
  ∀ x : Fin q.cols → ℚ,
    (∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)) →
    0 < out.1 ∧ ∀ (i : Fin q.cols) (j : Fin ks.length), i.val = j.val →
      x i = (out.2 (ks.get j) : ℚ) / out.1

/-- Every rational recovery of the final face agrees coordinatewise
with Astra's normal-equation output, regardless of pivot choices. -/
theorem policy_point [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (is : List ι) (ks : List κ)
    (hi : ∀ i, i ∈ is) (hk : ∀ j, j ∈ ks) (nd : ks.Nodup) (cube : InCube A b) :
    Agrees (lastSystem (policy A b is ks) is.length) ks (boxSolve A b is ks) := by
  rw [policy_final]
  let s := grow (fun t => answer (boxRows A b is ks t)) is ∅
  let ids := [false,true].product is
  let e : Fin ks.length ≃ κ := Equiv.ofBijective ks.get
    ⟨List.nodup_iff_injective_get.mp nd,fun j => List.mem_iff_get.mp (hk j)⟩
  intro x rows
  let y : κ → ℝ := fun k => (x (e.symm k) : ℝ)
  have fits : LP.Face.Fits A b s y := by
    apply (paired_iff A b s y).mp
    intro i
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp (show i ∈ ids from
      List.mem_product.mpr ⟨by cases i.1 <;> simp,hi _⟩)
    have eq : (∑ j, (paired A s (ids.get k) (ks.get j) : ℝ)*y (e j)) =
        LP.Face.value (paired A s) y (ids.get k) :=
      e.sum_comp (fun j => (paired A s (ids.get k) j : ℝ)*y j)
    rw [← eq]
    have h : (∑ j, (paired A s (ids.get k) (ks.get j) : ℚ)*x j) ≤
        (target b s (ids.get k) : ℚ) := rows k
    simpa only [y,Equiv.symm_apply_apply,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using
      (Rat.cast_le (K := ℝ)).mpr h
  have hit : Hit A b ∅ := ⟨y,fits.1,by simp⟩
  obtain ⟨hitS,maxi⟩ := maximal A b _ (box_decides A b is ks hi hk nd cube) is hi hit
  have sol : (mask A s).map (Int.castRingHom ℝ) *ᵥ y = (Int.castRingHom ℝ) ∘ rhs b s := by
    funext i
    change LP.Face.value (mask A s) y i = ((rhs b s i : ℤ) : ℝ)
    rw [mask_value]
    by_cases h : i ∈ s
    · simpa [rhs,h] using fits.2 i h
    simp [rhs,h]
  let out := normal (mask A s) (rhs b s)
  obtain ⟨pos,eq⟩ := normal_spec _ _ _ sol (full_rank A b cube s hitS maxi)
    (fun j => (cube y fits.1 j).1)
  refine ⟨pos,fun i j same => ?_⟩
  have ij : i = j := Fin.ext same
  subst i
  have ans : (x j : ℝ) = (out.2 (ks.get j) : ℝ) / out.1 := by
    change _ = (out.2 (e j) : ℝ) / out.1
    unfold out
    rw [eq,mul_div_cancel_left₀ _ (by exact_mod_cast pos.ne')]
    simp only [y,Equiv.symm_apply_apply]
  change x j = (out.2 (ks.get j) : ℚ) / out.1
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact ans

#print axioms policy_point
end CorrelationClustering.Astra.UnitBox

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- One graph trial. Failure detects infeasibility and every returned
rational coordinate equals the ratio in the point used by boxRoutine. -/
theorem graph_point (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    let A := dense vs r rs
    let b := right rs
    let ks := boxCols vs r
    let is := indices rs
    let q := lastSystem (policy A b is ks) rs.length
    (Feasible q ↔ Hit A b ∅) ∧ Agrees q ks (boxSolve A b is ks) := by
  intro rs A b ks is q
  have cube : InCube A b := dense_cube all nd pos neg B r hb
  unfold q
  rw [← show is.length = rs.length from indices_size rs]
  exact ⟨final_feasible A b is ks (indices_all rs) (box_cols_all vs r) (List.nodup_dedup _) cube,
    policy_point A b is ks (indices_all rs) (box_cols_all vs r) (List.nodup_dedup _) cube⟩

#print axioms graph_point
end CorrelationClustering.Astra.UnitBox
