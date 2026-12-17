import CorrelationClustering.AstraSlack
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Pivot projection for `grid_repair`

`grid_repair` turns a point whose violations are tiny into an exact
solution, provided a `project` step exists. This module proves that step
for integer systems `A x ≥ b`.

Take the rows that are near tight at threshold `t`. Choose a maximal
linearly independent set `S` among them and form the integer Gram matrix
`G = B Bᵀ` of those rows. Move along `Bᵀ w`, where
`w = -adj(G) r / det G` and `r` is the residual vector on `S`. Then:

* the rows in `S` become exactly tight;
* every other near row is a rational combination of `S`, so its new slack
  is an integer divided by `det G`, and is either `0` or at least
  `1 / pivotDen`;
* every slack moves by at most `pivotGain * t`.

`weak_exact` combines this with `grid_repair`. A rational point that
violates every row by at most `1/(2 D (K+1) K^m)` implies an exact rational
solution. Here `D = pivotDen n M`, `K = pivotGain n M`, `n` is the number of
variables and `m` the number of rows. The bit length of this precision is
polynomial in `m`, `n` and `log M`.
-/

namespace CorrelationClustering.Astra.LP
open Matrix

/-- Slack of the integer inequality `∑ j, A i j * x j ≥ b i`. -/
def rowSlack {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (b : ι → ℤ) (x : κ → ℚ) (i : ι) : ℚ :=
  ∑ j, (A i j : ℚ) * x j - b i

/-- Bound on Gram entries for `n` variables and coefficients at most `M`. -/
def gramBound (n M : ℕ) : ℕ := max (n * M ^ 2) 1

/-- Bound on Gram determinants and adjugate entries. -/
def pivotDen (n M : ℕ) : ℕ := n.factorial * gramBound n M ^ n

/-- Bound on the factor by which a slack may move. -/
def pivotGain (n M : ℕ) : ℕ := (n + 1) ^ 3 * M ^ 2 * pivotDen n M

theorem one_le_gramBound (n M : ℕ) : 1 ≤ gramBound n M := le_max_right _ _

theorem one_le_pivotDen (n M : ℕ) : 1 ≤ pivotDen n M :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero n)
    (pow_ne_zero _ (Nat.one_le_iff_ne_zero.mp (one_le_gramBound n M))))

theorem one_le_pivotGain (n M : ℕ) (hM : 1 ≤ M) : 1 ≤ pivotGain n M := by
  unfold pivotGain
  have := one_le_pivotDen n M
  have : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr

/-! ### Small lemmas -/

theorem det_le {p : Type*} [Fintype p] [DecidableEq p] (H : Matrix p p ℤ) (L : ℕ)
    (bound : ∀ i j, |H i j| ≤ L) :
    |H.det| ≤ (Fintype.card p).factorial * (L : ℤ) ^ Fintype.card p := by
  rw [Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have sign (s : Equiv.Perm p) : |(Equiv.Perm.sign s : ℤ)| = 1 := by
    rw [← Int.natCast_natAbs, Int.units_natAbs]; rfl
  calc
    _ ≤ ∑ _s : Equiv.Perm p, ∏ _i : p, (L : ℤ) := by
      apply Finset.sum_le_sum
      intro s _
      rw [Int.cast_id, abs_mul, sign, one_mul, Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => bound _ _)
    _ = _ := by simp [Fintype.card_perm]

theorem grid_gap (q : ℚ) (z d : ℤ) (D : ℕ) (hd : d ≠ 0) (hD : |d| ≤ D)
    (hq : q * d = z) (hne : q ≠ 0) : 1 / (D : ℚ) ≤ |q| := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hne (show (d : ℚ) ≠ 0 by exact_mod_cast hd) (by simpa using hq)
  have z1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz
  have dD : |(d : ℚ)| ≤ D := by exact_mod_cast hD
  have d0 : (0 : ℚ) < |(d : ℚ)| := abs_pos.mpr (by exact_mod_cast hd)
  have hD0 : (0 : ℚ) < D := d0.trans_le dD
  rw [div_le_iff₀ hD0]
  calc (1 : ℚ) ≤ |(z : ℚ)| := z1
    _ = |q| * |(d : ℚ)| := by rw [← hq, abs_mul]
    _ ≤ |q| * D := mul_le_mul_of_nonneg_left dD (abs_nonneg q)

theorem sum_bound {κ : Type*} [Fintype κ] (a : κ → ℤ) (v : κ → ℚ) (M : ℕ) (c : ℚ)
    (ha : ∀ j, |a j| ≤ M) (hv : ∀ j, |v j| ≤ c) :
    |∑ j, (a j : ℚ) * v j| ≤ Fintype.card κ * M * c := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _j : κ, (M : ℚ) * c := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (by exact_mod_cast ha j) (hv j) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem gram_det_ne_zero {p κ : Type*} [Fintype p] [DecidableEq p] [Fintype κ]
    (B : Matrix p κ ℚ) (h : LinearIndependent ℚ (fun k => B k)) : (B * Bᵀ).det ≠ 0 := by
  intro e
  obtain ⟨v, hv, null⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  have mem : v ∈ LinearMap.ker (Bᵀᵀ * Bᵀ).mulVecLin := by
    rw [transpose_transpose]; exact null
  rw [Matrix.ker_mulVecLin_transpose_mul_self] at mem
  have zero : ∑ k, v k • B k = 0 := by
    have : Bᵀ *ᵥ v = 0 := mem
    funext j
    have := congrFun this j
    simpa [mulVec, dotProduct, mul_comm] using this
  exact hv (funext fun k => Fintype.linearIndependent_iff.mp h v zero k)

theorem indep_card_le {p κ : Type*} [Fintype p] [Fintype κ]
    (B : Matrix p κ ℚ) (h : LinearIndependent ℚ (fun k => B k)) :
    Fintype.card p ≤ Fintype.card κ := by
  simpa [Module.finrank_fintype_fun_eq_card] using h.fintype_card_le_finrank

theorem adj_bound {p : Type*} [Fintype p] [DecidableEq p] (G : Matrix p p ℤ) (L : ℕ) (hL : 1 ≤ L)
    (bound : ∀ i j, |G i j| ≤ L) (k l : p) :
    |G.adjugate k l| ≤ (Fintype.card p).factorial * (L : ℤ) ^ Fintype.card p := by
  rw [adjugate_apply]
  apply det_le
  intro i j
  rw [updateRow_apply]
  split_ifs
  · rcases eq_or_ne j k with rfl | hjk
    · simp; exact_mod_cast hL
    · simp [Pi.single_apply, hjk]
  · exact bound i j

theorem select_rows {ι V : Type*} [AddCommGroup V] [Module ℚ V] (v : ι → V) (T : Set ι) :
    ∃ S ⊆ T, LinearIndepOn ℚ v S ∧ ∀ i ∈ T, v i ∈ Submodule.span ℚ (v '' S) := by
  classical
  let w : ι → V := fun i => if i ∈ T then v i else 0
  obtain ⟨S, ind, max⟩ := exists_maximal_linearIndepOn ℚ w
  have sub : S ⊆ T := by
    intro i hi
    by_contra hT
    have := ind.ne_zero hi
    simp [w, hT] at this
  have agree : Set.EqOn w v S := fun i hi => by simp [w, sub hi]
  have img : w '' S = v '' S := Set.image_congr agree
  refine ⟨S, sub, (linearIndepOn_congr agree).mp ind, fun i hi => ?_⟩
  by_cases hS : i ∈ S
  · exact Submodule.subset_span ⟨i, hS, rfl⟩
  · obtain ⟨a, ha, mem⟩ := max i hS
    rw [img] at mem
    have hw : w i = v i := by simp [w, hi]
    rw [hw] at mem
    have := Submodule.smul_mem _ a⁻¹ mem
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this

/-- The `p × p` factorial bound is at most the `n × n` one when `p ≤ n`. -/
theorem fact_pow_le {p n L : ℕ} (hp : p ≤ n) (hL : 1 ≤ L) :
    p.factorial * L ^ p ≤ n.factorial * L ^ n :=
  Nat.mul_le_mul (Nat.factorial_le hp) (Nat.pow_le_pow_right hL hp)

theorem rowSlack_add {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (b : ι → ℤ) (x u : κ → ℚ) (i : ι) :
    rowSlack A b (x + u) i = rowSlack A b x i + ∑ j, (A i j : ℚ) * u j := by
  simp only [rowSlack, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-! ### The projection step -/

theorem pivot_project {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (hM : 1 ≤ M) (bound : ∀ i j, |A i j| ≤ M)
    (x : κ → ℚ) (t : ℚ) (ht : 0 ≤ t) :
    ∃ y : κ → ℚ,
      (∀ i, |rowSlack A b x i| ≤ t → rowSlack A b y i ≠ 0 →
        1 / (pivotDen (Fintype.card κ) M : ℚ) ≤ |rowSlack A b y i|) ∧
      ∀ i, |rowSlack A b y i - rowSlack A b x i| ≤ (pivotGain (Fintype.card κ) M : ℚ) * t := by
  classical
  set n := Fintype.card κ with hn
  set L := gramBound n M
  set D := pivotDen n M
  have hL : 1 ≤ L := one_le_gramBound n M
  have hD1 : 1 ≤ D := one_le_pivotDen n M
  let row : ι → κ → ℚ := fun i j => (A i j : ℚ)
  obtain ⟨S, hST, indep, span⟩ := select_rows row {i | |rowSlack A b x i| ≤ t}
  let Bz : Matrix S κ ℤ := fun k j => A k j
  let Bq : Matrix S κ ℚ := fun k j => (A k j : ℚ)
  let Gz : Matrix S S ℤ := Bz * Bzᵀ
  let Gq : Matrix S S ℚ := Bq * Bqᵀ
  let f := Int.castRingHom ℚ
  have hGq : Gq = f.mapMatrix Gz := by
    ext k l
    simp [Gq, Gz, Bq, Bz, Matrix.mul_apply, f]
  have hdet : Gq.det = (Gz.det : ℚ) := by
    rw [hGq, ← RingHom.map_det]; rfl
  have hadj (k l : S) : Gq.adjugate k l = (Gz.adjugate k l : ℚ) := by
    rw [hGq, ← RingHom.map_adjugate]; rfl
  have indepB : LinearIndependent ℚ (fun k => Bq k) := indep
  have hS : Fintype.card S ≤ n := indep_card_le Bq indepB
  have det_ne : Gz.det ≠ 0 := by
    have := gram_det_ne_zero Bq indepB
    rw [show Bq * Bqᵀ = Gq from rfl, hdet] at this
    exact_mod_cast this
  have detq_ne : (Gz.det : ℚ) ≠ 0 := by exact_mod_cast det_ne
  -- Gram entries
  have gram_entry (k l : S) : |Gz k l| ≤ L := by
    have h1 : |Gz k l| ≤ n * M ^ 2 := by
      show |∑ j, A k j * A l j| ≤ _
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      calc
        _ ≤ ∑ _j : κ, (M : ℤ) ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, sq]
          exact mul_le_mul (bound _ _) (bound _ _) (abs_nonneg _) (by positivity)
        _ = _ := by simp [hn]
    exact h1.trans (by exact_mod_cast le_max_left (n * M ^ 2) 1)
  have det_le_D : |Gz.det| ≤ D := by
    have := det_le Gz L gram_entry
    refine this.trans ?_
    exact_mod_cast fact_pow_le hS hL
  have adj_le_D (k l : S) : |Gz.adjugate k l| ≤ D := by
    have := adj_bound Gz L hL gram_entry k l
    refine this.trans ?_
    exact_mod_cast fact_pow_le hS hL
  have det_ge : (1 : ℚ) ≤ |(Gz.det : ℚ)| := by
    have : (1 : ℤ) ≤ |Gz.det| := Int.one_le_abs det_ne
    exact_mod_cast this
  -- the correction
  let r : S → ℚ := fun k => rowSlack A b x k
  let w : S → ℚ := fun k => -((Gz.det : ℚ)⁻¹ * ∑ l, (Gz.adjugate k l : ℚ) * r l)
  let u : κ → ℚ := fun j => ∑ k : S, (A k j : ℚ) * w k
  have hw : Gq *ᵥ w = -r := by
    have hw' : w = -((Gq.det)⁻¹ • (Gq.adjugate *ᵥ r)) := by
      funext k
      simp only [w, hdet, hadj, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    rw [hw', mulVec_neg, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec_assoc, one_mulVec,
      smul_smul, inv_mul_cancel₀ (by rw [hdet]; exact detq_ne), one_smul]
  have tight (k : S) : rowSlack A b (x + u) k = 0 := by
    rw [rowSlack_add]
    have : ∑ j, (A k j : ℚ) * u j = (Gq *ᵥ w) k := by
      simp only [u, Gq, ← mulVec_mulVec]
      simp only [mulVec, dotProduct, transpose_apply, Bq]
    rw [this, hw]
    simp [r]
  refine ⟨x + u, ?_, ?_⟩
  · -- near rows lie on the grid `(1 / det G) ℤ`
    intro i near hne
    have hi : row i ∈ Submodule.span ℚ (Set.range fun k : S => row k) := by
      rw [← Set.image_eq_range]; exact span i near
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hi
    have rowi (j : κ) : (A i j : ℚ) = ∑ k, μ k * (A k j : ℚ) := by
      have := congrFun hμ j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row] at this
      exact this.symm
    -- slack of row i is a combination of the tight slacks
    have slack_i : rowSlack A b (x + u) i = ∑ k, μ k * (b k : ℚ) - b i := by
      have tk (k : S) : ∑ j, (A k j : ℚ) * (x + u) j = b k := by
        have := tight k; unfold rowSlack at this; linarith
      unfold rowSlack
      simp_rw [rowi, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← tk k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    -- det G • μ = adj G *ᵥ (B *ᵥ row i)
    let cz : S → ℤ := fun k => ∑ j, A k j * A i j
    have hc : Gq *ᵥ μ = fun k => (cz k : ℚ) := by
      funext k
      simp only [Gq, ← mulVec_mulVec, cz]
      simp only [mulVec, dotProduct, transpose_apply, Bq, Int.cast_sum, Int.cast_mul, rowi]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k' _ => by ring
    have hμd (k : S) : (Gz.det : ℚ) * μ k = ((Gz.adjugate *ᵥ cz) k : ℤ) := by
      have := congrFun (congrArg (Gq.adjugate *ᵥ ·) hc) k
      simp only [mulVec_mulVec, adjugate_mul, smul_mulVec_assoc, one_mulVec, Pi.smul_apply,
        smul_eq_mul, hdet] at this
      rw [this]
      simp only [mulVec, dotProduct, hadj, Int.cast_sum, Int.cast_mul]
    apply grid_gap _ (∑ k, (Gz.adjugate *ᵥ cz) k * b k - b i * Gz.det) Gz.det D det_ne det_le_D
      _ hne
    rw [slack_i]
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hμd k]; ring
  · -- every slack moves by at most `pivotGain * t`
    intro i
    rw [rowSlack_add, add_sub_cancel_left]
    have hr (l : S) : |r l| ≤ t := hST l.2
    have hwk (k : S) : |w k| ≤ n * D * t := by
      have hsum := sum_bound (fun l => Gz.adjugate k l) r D t (adj_le_D k) hr
      simp only [w, abs_neg, abs_mul, abs_inv]
      calc
        _ ≤ 1 * (Fintype.card S * D * t) := by
          apply mul_le_mul (inv_le_one_of_one_le₀ det_ge) hsum (abs_nonneg _) zero_le_one
        _ ≤ n * D * t := by
          rw [one_mul]
          gcongr
    have huj (j : κ) : |u j| ≤ n * M * (n * D * t) := by
      have hsum := sum_bound (fun k : S => A k j) w M (n * D * t) (fun k => bound _ _) hwk
      refine hsum.trans ?_
      have : 0 ≤ (n : ℚ) * D * t := by positivity
      gcongr
    have hfin := sum_bound (fun j => A i j) u M _ (fun j => bound _ _) huj
    refine hfin.trans ?_
    rw [← hn]
    unfold pivotGain
    push_cast
    have hn3 : (n : ℚ) ^ 3 ≤ ((n : ℚ) + 1) ^ 3 := by gcongr; linarith
    have : 0 ≤ (M : ℚ) ^ 2 * D * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hn3 this]

/-! ### Exact feasibility from a weak solution -/

theorem weak_exact {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (hM : 1 ≤ M) (bound : ∀ i j, |A i j| ≤ M)
    (x : κ → ℚ) (δ : ℚ) (hd : 0 < δ) (weak : ∀ i, -δ ≤ rowSlack A b x i)
    (precise : ((pivotGain (Fintype.card κ) M : ℚ) + 1) *
        (δ * (pivotGain (Fintype.card κ) M : ℚ) ^ Fintype.card ι) <
      1 / (pivotDen (Fintype.card κ) M : ℚ)) :
    ∃ y : κ → ℚ, ∀ i, (b i : ℚ) ≤ ∑ j, (A i j : ℚ) * y j := by
  have hK : (1 : ℚ) ≤ pivotGain (Fintype.card κ) M := by
    exact_mod_cast one_le_pivotGain _ M hM
  obtain ⟨y, hy⟩ := grid_repair (fun i y => rowSlack A b y i) x _ δ _ hK hd weak precise
    (fun t lo _ => pivot_project A b M hM bound x t (hd.le.trans lo))
  exact ⟨y, fun i => by have := hy i; simp only [rowSlack] at this; linarith⟩

/-- An explicit precision: violations of at most `1 / (2 D (K+1) K^m)` suffice. -/
theorem weak_exact_explicit {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (hM : 1 ≤ M) (bound : ∀ i j, |A i j| ≤ M)
    (x : κ → ℚ)
    (weak : ∀ i, -(1 / (2 * (pivotDen (Fintype.card κ) M : ℚ) *
        ((pivotGain (Fintype.card κ) M : ℚ) + 1) *
        (pivotGain (Fintype.card κ) M : ℚ) ^ Fintype.card ι)) ≤ rowSlack A b x i) :
    ∃ y : κ → ℚ, ∀ i, (b i : ℚ) ≤ ∑ j, (A i j : ℚ) * y j := by
  set D : ℚ := (pivotDen (Fintype.card κ) M : ℚ)
  set K : ℚ := (pivotGain (Fintype.card κ) M : ℚ)
  have hD : 0 < D := by
    have := one_le_pivotDen (Fintype.card κ) M
    simp only [D]; exact_mod_cast this
  have hK : 1 ≤ K := by
    have := one_le_pivotGain (Fintype.card κ) M hM
    simp only [K]; exact_mod_cast this
  have hKm : 0 < K ^ Fintype.card ι := pow_pos (by linarith) _
  refine weak_exact A b M hM bound x _ (by positivity) weak ?_
  rw [show (K + 1) * (1 / (2 * D * (K + 1) * K ^ Fintype.card ι) * K ^ Fintype.card ι) = 1 / (2 * D)
    by field_simp; ring]
  rw [one_div_lt_one_div (by positivity) hD]
  linarith

/-! ### The contract for a weak feasibility routine -/

/-- The precision used by `weak_exact_explicit`. -/
def weakPrecision (m n M : ℕ) : ℚ :=
  1 / (2 * (pivotDen n M : ℚ) * ((pivotGain n M : ℚ) + 1) * (pivotGain n M : ℚ) ^ m)

/-- The radius of the ℓ∞ ball that a feasible point gives the relaxed region. -/
def weakRadius (m n M : ℕ) : ℚ := weakPrecision m n M / (n * M)

theorem weakPrecision_pos (m n M : ℕ) (hM : 1 ≤ M) : 0 < weakPrecision m n M := by
  have hD : (0 : ℚ) < pivotDen n M := by exact_mod_cast one_le_pivotDen n M
  have hK : (0 : ℚ) < pivotGain n M := by exact_mod_cast one_le_pivotGain n M hM
  unfold weakPrecision
  positivity

/-- An exactly feasible point keeps every row `δ`-feasible on the ℓ∞ ball of
radius `δ / (n M)`. -/
theorem ball_weak {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (bound : ∀ i j, |A i j| ≤ M) (x z : κ → ℚ) (δ : ℚ) (hδ : 0 ≤ δ)
    (feas : ∀ i, 0 ≤ rowSlack A b x i)
    (near : ∀ j, |z j - x j| ≤ δ / (Fintype.card κ * M)) (i : ι) :
    -δ ≤ rowSlack A b z i := by
  have hz : z = x + (z - x) := by abel
  have move := sum_bound (fun j => A i j) (z - x) M _ (fun j => bound _ _) near
  have cap : (Fintype.card κ : ℚ) * M * (δ / (Fintype.card κ * M)) ≤ δ := by
    rcases eq_or_ne ((Fintype.card κ : ℚ) * M) 0 with h | h
    · rw [h, zero_mul]; exact hδ
    · rw [mul_div_cancel₀ _ h]
  rw [hz, rowSlack_add]
  have := (abs_le.mp move).1
  linarith [feas i]

/-- Exact feasibility reduces to weak feasibility. Let a routine return only
points whose violations are at most `weakPrecision`. Suppose it succeeds
whenever the relaxed region contains an ℓ∞ ball of radius `weakRadius`.
Then it succeeds exactly when the integer system has a rational solution. -/
theorem weak_decides {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (hM : 1 ≤ M) (bound : ∀ i j, |A i j| ≤ M)
    (out : Option (κ → ℚ))
    (sound : ∀ z, out = some z →
      ∀ i, -weakPrecision (Fintype.card ι) (Fintype.card κ) M ≤ rowSlack A b z i)
    (complete : (∃ c : κ → ℚ, ∀ z : κ → ℚ,
        (∀ j, |z j - c j| ≤ weakRadius (Fintype.card ι) (Fintype.card κ) M) →
        ∀ i, -weakPrecision (Fintype.card ι) (Fintype.card κ) M ≤ rowSlack A b z i) →
      out.isSome) :
    out.isSome ↔ ∃ y : κ → ℚ, ∀ i, (b i : ℚ) ≤ ∑ j, (A i j : ℚ) * y j := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
    exact weak_exact_explicit A b M hM bound z (sound z hz)
  · rintro ⟨y, hy⟩
    apply complete
    refine ⟨y, fun z near i => ?_⟩
    apply ball_weak A b M bound y z _ (weakPrecision_pos _ _ M hM).le
      (fun i => by simp only [rowSlack]; linarith [hy i]) near

/-! ### Bit size of the precision -/

theorem pivotGain_le (n M : ℕ) :
    pivotDen n M ≤ ((n + 1) * (M + 1)) ^ (3 * n) ∧
      pivotGain n M ≤ ((n + 1) * (M + 1)) ^ (3 * n + 5) := by
  set B := (n + 1) * (M + 1)
  have nB : n + 1 ≤ B := Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
  have MB : M + 1 ≤ B := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hfact : n.factorial ≤ B ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)
  have hgram : gramBound n M ≤ B ^ 2 := by
    apply max_le
    · calc n * M ^ 2 ≤ (n + 1) ^ 2 * (M + 1) ^ 2 :=
            Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) 2)
        _ = B ^ 2 := by simp only [B, mul_pow]
    · exact Nat.one_le_pow _ _ (by omega)
  have hD : pivotDen n M ≤ B ^ (3 * n) := by
    unfold pivotDen
    calc n.factorial * gramBound n M ^ n ≤ B ^ n * (B ^ 2) ^ n :=
          Nat.mul_le_mul hfact (Nat.pow_le_pow_left hgram n)
      _ = B ^ (3 * n) := by rw [← pow_mul, ← pow_add]; ring_nf
  refine ⟨hD, ?_⟩
  unfold pivotGain
  calc (n + 1) ^ 3 * M ^ 2 * pivotDen n M ≤ B ^ 3 * B ^ 2 * B ^ (3 * n) := by
        gcongr
        omega
    _ = B ^ (3 * n + 5) := by rw [← pow_add, ← pow_add]; ring_nf

/-- The precision of `weak_exact_explicit` has polynomially many bits:
its reciprocal is at most `((n+1)(M+1))^((3n+5)(m+2))`. -/
theorem weakPrecision_bits (m n M : ℕ) (hM : 1 ≤ M) :
    1 / weakPrecision m n M ≤ (((n + 1) * (M + 1)) ^ ((3 * n + 5) * (m + 2)) : ℕ) := by
  set B := (n + 1) * (M + 1)
  have hB : 2 ≤ B := by
    have : 2 ≤ M + 1 := by omega
    calc 2 = 1 * 2 := rfl
      _ ≤ B := Nat.mul_le_mul (Nat.succ_pos n) this
  obtain ⟨hD, hK⟩ := pivotGain_le n M
  have K1 := one_le_pivotGain n M hM
  have nat : 2 * pivotDen n M * (pivotGain n M + 1) * pivotGain n M ^ m ≤
      B ^ ((3 * n + 5) * (m + 2)) := by
    calc 2 * pivotDen n M * (pivotGain n M + 1) * pivotGain n M ^ m
        ≤ B * B ^ (3 * n) * (B * B ^ (3 * n + 5)) * (B ^ (3 * n + 5)) ^ m := by
          gcongr
          calc pivotGain n M + 1 ≤ 2 * pivotGain n M := by omega
            _ ≤ B * B ^ (3 * n + 5) := Nat.mul_le_mul hB hK
      _ = B ^ ((3 * n + 5) * m + 6 * n + 7) := by
          rw [← pow_mul, ← pow_succ', ← pow_succ', ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ ((3 * n + 5) * (m + 2)) := Nat.pow_le_pow_right (by omega) (by ring_nf; omega)
  unfold weakPrecision
  rw [one_div_one_div]
  exact_mod_cast nat

#print axioms weakPrecision_bits
#print axioms pivot_project
#print axioms weak_exact
#print axioms weak_exact_explicit
#print axioms ball_weak
#print axioms weak_decides

end CorrelationClustering.Astra.LP
