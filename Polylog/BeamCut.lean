import Polylog.SlackGap
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/- Modified for this Lean 4.37 project from OpenAI's Lean math library
at 231fff3d84657fd4e36282e32c099d048bbe6b68, KMedianRecovery,
under Apache 2.0. See LICENSE-Box and REFERENCE.md. Imports narrowed,
source sections selected and combined. The exact feasibility argument
uses this project's rational minimum bound. -/

-- Source Recovery/Row.lean
namespace OAI

namespace MetricKMedianRecovery.RationalLinearFeasibility

structure Row (n : ℕ) where
  coeff : Fin n → ℚ
  bound : ℚ

def Row.value {n : ℕ} (r : Row n) (x : Fin n → ℚ) : ℚ := ∑ i, r.coeff i * x i
noncomputable def Row.realValue {n : ℕ} (r : Row n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (r.coeff i : ℝ) * x i

def Row.Holds {n : ℕ} (r : Row n) (x : Fin n → ℚ) : Prop := r.value x ≤ r.bound
noncomputable def Row.RealHolds {n : ℕ} (r : Row n) (x : Fin n → ℝ) : Prop := r.realValue x ≤ r.bound
instance {n : ℕ} (r : Row n) (x : Fin n → ℚ) : Decidable (r.Holds x) := inferInstanceAs (Decidable (_ ≤ _))

end MetricKMedianRecovery.RationalLinearFeasibility
end OAI

-- Source Recovery/KindRows.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open scoped InnerProductSpace

lemma scalar_cut_bound (d s t : ℝ) (hd : 1<d) (hs : s≤1) (ht0 : t≤0) (ht1 : -1≤t) :
    (d^2-1)/d^2*(s+2*t/(d+1)+(1/(d+1))^2)+
      (2*(d+1)/d^2)*(t+1/(d+1))^2 ≤ 1 := by
  have hd0 : d≠0 := by linarith
  have hdp : d+1≠0 := by linarith
  have heq : (d^2-1)/d^2*(s+2*t/(d+1)+(1/(d+1))^2)+
      (2*(d+1)/d^2)*(t+1/(d+1))^2 =
        ((d^2-1)*s+2*(d+1)*(t^2+t)+1)/d^2 := by
    field_simp
    ring
  rw [heq]
  apply (div_le_one (sq_pos_of_ne_zero hd0)).mpr
  have htn : t^2+t≤0 := by
    have hh := mul_nonpos_of_nonpos_of_nonneg ht0 (show 0≤t+1 by linarith)
    nlinarith
  have hh1 := mul_nonneg (show 0≤d^2-1 by nlinarith) (sub_nonneg.mpr hs)
  have hh2 := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*(d+1) by linarith) htn
  nlinarith

lemma determinant_growth (n : ℕ) (hn : 2≤n) :
    1+1/(n:ℝ) ≤ (( (n:ℝ)^2-1)/(n:ℝ)^2)^n * (((n:ℝ)+1)/((n:ℝ)-1)) := by
  have hp : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn0 : (n:ℝ)≠0 := by positivity
  have hnm : (n:ℝ)-1≠0 := by linarith
  have hneg : (-1:ℝ)≤ -(1/(n:ℝ)^2) := by
    have hh : (1:ℝ)≤(n:ℝ)^2 := by nlinarith
    have hq : 1/(n:ℝ)^2≤1 := (div_le_one (by positivity)).mpr hh
    linarith
  have hb := one_add_mul_le_pow (show (-2:ℝ)≤ -(1/(n:ℝ)^2) by linarith) n
  have hbase : 1 + -(1/(n:ℝ)^2) = ((n:ℝ)^2-1)/(n:ℝ)^2 := by
    field_simp
    ring
  have hleft : 1+(n:ℝ)*-(1/(n:ℝ)^2) = 1-1/(n:ℝ) := by
    field_simp
    ring
  have hpow : 1-1/(n:ℝ) ≤ (((n:ℝ)^2-1)/(n:ℝ)^2)^n := by
    rwa [hbase,hleft] at hb
  calc
    _ = (1-1/(n:ℝ))*(((n:ℝ)+1)/((n:ℝ)-1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (div_nonneg (by positivity) (by linarith))

end MetricKMedianRecovery.Ellipsoid

end OAI

-- Source Encoding/CutMatrix.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cutMatrix (d : ℝ) (M : Matrix V V ℝ) (u : V → ℝ) : Matrix V V ℝ :=
  ((d^2-1)/d^2) • M + (2*(d+1)/d^2) • vecMulVec (M *ᵥ u) (M *ᵥ u)

def quad (M : Matrix V V ℝ) (x : V → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

omit [DecidableEq V] in
lemma cutMatrix_pos (d : ℝ) (hd : 1<d) (M : Matrix V V ℝ) (hM : M.PosDef)
    (u : V → ℝ) : (cutMatrix d M u).PosDef := by
  have hα : 0<(d^2-1)/d^2 := div_pos (by nlinarith) (by positivity)
  have hβ : 0≤2*(d+1)/d^2 := by positivity
  have hh : (vecMulVec (M *ᵥ u) (M *ᵥ u)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (M *ᵥ u)
  exact (hM.smul hα).add_posSemidef (hh.smul hβ)

omit [DecidableEq V] in
lemma quad_cutMatrix (d : ℝ) (M : Matrix V V ℝ) (u x : V → ℝ) :
    quad (cutMatrix d M u) x = (d^2-1)/d^2*quad M x+
      (2*(d+1)/d^2)*(x ⬝ᵥ (M *ᵥ u))^2 := by
  simp only [quad,cutMatrix,add_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_smul,vecMulVec_mulVec,op_smul_eq_smul,smul_eq_mul]
  rw [dotProduct_comm (M *ᵥ u) x]
  ring

omit [DecidableEq V] in
lemma bilinear_symm (M : Matrix V V ℝ) (hM : M.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  have ht : Mᵀ=M := (isHermitian_iff_isSymm.mp hM).eq
  simpa only [ht] using dotProduct_transpose_mulVec M x y

omit [DecidableEq V] in
lemma quad_add_scaled (M : Matrix V V ℝ) (hM : M.IsHermitian) (x u : V → ℝ) (t : ℝ) :
    quad M (x+t • u)=quad M x+2*t*(u ⬝ᵥ (M *ᵥ x))+t^2*quad M u := by
  simp only [quad,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  rw [bilinear_symm M hM x u]
  ring

omit [DecidableEq V] in
lemma quad_nonneg (M : Matrix V V ℝ) (hM : M.PosSemidef) (x : V → ℝ) : 0≤quad M x := by
  simpa only [star_trivial,quad] using hM.dotProduct_mulVec_nonneg x

omit [DecidableEq V] in

lemma matrix_cut_contains (d : ℝ) (hd : 1<d) (M : Matrix V V ℝ) (hM : M.PosDef)
    (u x : V → ℝ) (hu : quad M u=1) (hx : quad M x≤1)
    (hcut : u ⬝ᵥ (M *ᵥ x)≤0) :
    quad (cutMatrix d M u) (x+(1/(d+1)) • u) ≤ 1 := by
  let t := u ⬝ᵥ (M *ᵥ x)
  have ht : -1≤t := by
    have hh := quad_nonneg M hM.posSemidef (x+(-t) • u)
    rw [quad_add_scaled M hM.isHermitian,hu] at hh
    change 0≤quad M x+2*(-t)*t+(-t)^2*1 at hh
    nlinarith
  have hh := scalar_cut_bound d (quad M x) t hd hx hcut ht
  rw [quad_cutMatrix,quad_add_scaled M hM.isHermitian,hu]
  have he : (x+(1/(d+1)) • u) ⬝ᵥ (M *ᵥ u) = t+1/(d+1) := by
    rw [add_dotProduct,smul_dotProduct,bilinear_symm M hM.isHermitian x u]
    change t+(1/(d+1))*quad M u=t+1/(d+1)
    rw [hu,mul_one]
  rw [he]
  convert hh using 1
  ring

lemma rank_one_det (M : Matrix V V ℝ) (hM : M.PosDef) (u : V → ℝ)
    (hu : quad M u=1) (γ : ℝ) :
    (M+γ • vecMulVec (M *ᵥ u) (M *ᵥ u)).det=M.det*(1+γ) := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos)
  have hinv : M⁻¹ *ᵥ (M *ᵥ u)=u := by
    rw [mulVec_mulVec,nonsing_inv_mul _ hunit,one_mulVec]
  rw [←smul_vecMulVec,vecMulVec_eq Unit,det_add_replicateCol_mul_replicateRow hunit]
  congr 1
  rw [det_unique]
  simp only [Matrix.add_apply,one_apply_eq]
  rw [Matrix.mul_assoc,←replicateCol_mulVec,mulVec_smul,hinv,
    replicateRow_mul_replicateCol_apply,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (M *ᵥ u) u]
  change 1+γ*quad M u=1+γ
  rw [hu,mul_one]

lemma cutMatrix_det (d : ℝ) (hd : 1<d) (M : Matrix V V ℝ) (hM : M.PosDef)
    (u : V → ℝ) (hu : quad M u=1) :
    (cutMatrix d M u).det = (((d^2-1)/d^2)^(Fintype.card V)*(d+1)/(d-1))*M.det := by
  have hd0 : d≠0 := by linarith
  have hdm : d-1≠0 := by linarith
  have hds : d^2-1≠0 := by nlinarith
  have he : cutMatrix d M u = ((d^2-1)/d^2) •
      (M+(2/(d-1)) • vecMulVec (M *ᵥ u) (M *ᵥ u)) := by
    unfold cutMatrix
    rw [smul_add,smul_smul]
    congr 2
    field_simp
    ring
  rw [he,det_smul,rank_one_det M hM u hu]
  have hc : 1+2/(d-1)=(d+1)/(d-1) := by field_simp; ring
  rw [hc]
  ring

end MetricKMedianRecovery.Ellipsoid

end OAI

-- Source Recovery/QuadSmulVec.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid

section
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V]

lemma quad_smul_vec (M : Matrix V V ℝ) (x : V → ℝ) (t : ℝ) :
    quad M (t • x)=t^2*quad M x := by
  simp only [quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

lemma quad_smul_matrix (M : Matrix V V ℝ) (x : V → ℝ) (t : ℝ) :
    quad (t • M) x=t*quad M x := by
  simp only [quad,smul_mulVec,dotProduct_smul,smul_eq_mul]

lemma quad_perturb (M : Matrix V V ℝ) (hM : M.PosSemidef) (x e : V → ℝ)
    (δ : ℝ) (hδ : 0<δ) (hx : quad M x≤1) (he : quad M e≤δ^2) :
    quad M (x+e)≤(1+δ)^2 := by
  let b := x ⬝ᵥ (M *ᵥ e)
  have hh := quad_nonneg M hM (e+(-δ) • x)
  rw [quad_add_scaled M hM.isHermitian] at hh
  change 0≤quad M e+2*(-δ)*b+(-δ)^2*quad M x at hh
  have hqx := mul_le_mul_of_nonneg_left hx (sq_nonneg δ)
  have hb : b≤δ := by nlinarith
  have hform := quad_add_scaled M hM.isHermitian x e 1
  simp only [one_smul,one_pow,one_mul,mul_one] at hform
  rw [bilinear_symm M hM.isHermitian e x] at hform
  change quad M (x+e)=quad M x+2*b+quad M e at hform
  nlinarith

lemma quad_cut_unit (d : ℝ) (hd : 1<d) (M : Matrix V V ℝ) (u : V → ℝ)
    (hu : quad M u=1) : quad (cutMatrix d M u) u=(d+1)^2/d^2 := by
  have hd0 : d≠0 := by linarith
  rw [quad_cutMatrix]
  change (d^2-1)/d^2*quad M u+(2*(d+1)/d^2)*(quad M u)^2=_
  rw [hu]
  field_simp
  ring

lemma center_inflation_scalar (d : ℝ) (hd : 1≤d) :
    (1-1/(8*d^2))*(1+1/(32*d^2))^2≤1 := by
  have hd0 : 0<d := by linarith
  have hz : 0<1/(32*d^2) := by positivity
  have he : 1/(8*d^2)=4*(1/(32*d^2)) := by ring
  rw [he]
  nlinarith [sq_nonneg (1/(32*d^2)),pow_nonneg hz.le 3]

lemma approximate_center_contains (d : ℝ) (hd : 1<d) (M : Matrix V V ℝ) (hM : M.PosDef)
    (u x : V → ℝ) (hu : quad M u=1) (hx : quad M x≤1)
    (hcut : u ⬝ᵥ (M *ᵥ x)≤0) (ρ : ℝ)
    (hρlo : 1-1/(32*d)≤ρ) (hρhi : ρ≤1) :
    quad ((1-1/(8*d^2)) • cutMatrix d M u) (x+(ρ/(d+1)) • u)≤1 := by
  have hd0 : 0<d := by linarith
  have hdp : d+1≠0 := by linarith
  let δ := 1/(32*d^2)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hlam : 0≤1-1/(8*d^2) := by
    have hh : 1/(8*d^2)≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  let e := ((ρ-1)/(d+1)) • u
  have he : quad (cutMatrix d M u) e≤δ^2 := by
    rw [quad_smul_vec,quad_cut_unit d hd M u hu]
    have heq : ((ρ-1)/(d+1))^2*((d+1)^2/d^2)=((1-ρ)/d)^2 := by
      field_simp
      ring
    rw [heq]
    have hg : 0≤(1-ρ)/d := div_nonneg (by linarith) hd0.le
    have hk : (1-ρ)/d≤δ := by
      apply (div_le_iff₀ hd0).mpr
      have hi : δ*d=1/(32*d) := by dsimp [δ]; field_simp
      rw [hi]
      linarith
    nlinarith
  have hq := quad_perturb (cutMatrix d M u) (cutMatrix_pos d hd M hM u).posSemidef
    (x+(1/(d+1)) • u) e δ hδ (matrix_cut_contains d hd M hM u x hu hx hcut) he
  have hid : x+(ρ/(d+1)) • u=(x+(1/(d+1)) • u)+e := by
    dsimp [e]
    rw [add_assoc,←add_smul]
    congr 2
    ring
  rw [hid,quad_smul_matrix]
  exact (mul_le_mul_of_nonneg_left hq hlam).trans (center_inflation_scalar d hd.le)

end

open Matrix
open scoped Matrix MatrixOrder
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma det_ge_one (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hbound : (M-1).PosSemidef) : 1≤M.det := by
  have he (i : V) : 1≤hM.eigenvalues i := by
    let v := hM.eigenvectorBasis i
    have hv : star (v : V → ℝ) ⬝ᵥ (v : V → ℝ)=1 := by
      rw [dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K]
      simp only [v,hM.eigenvectorBasis.orthonormal.1 i,one_pow,algebraMap.coe_one]
    have hp := hbound.dotProduct_mulVec_nonneg (v : V → ℝ)
    simp only [sub_mulVec,one_mulVec,dotProduct_sub,hv] at hp
    have hval := hM.eigenvalues_eq i
    change hM.eigenvalues i = star (v : V → ℝ) ⬝ᵥ (M *ᵥ (v : V → ℝ)) at hval
    linarith
  rw [hM.det_eq_prod_eigenvalues]
  exact Finset.one_le_prod₀ fun index _ => by simpa using he index

lemma det_mono_posDef (A B : Matrix V V ℝ) (hA : A.PosDef)
    (hBA : (B-A).PosSemidef) : A.det≤B.det := by
  let S : Matrix V V ℝ := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hsq : S*S=A := by simpa only [S,pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have hSd : S.det≠0 := by
    intro he
    have hh := congrArg Matrix.det hsq
    rw [det_mul,he,zero_mul] at hh
    linarith [hA.det_pos]
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hSd
  let K := S⁻¹
  have hKherm : K.IsHermitian := hS.inv.isHermitian
  have hconj : K*A*K=1 := by
    rw [←hsq]
    change S⁻¹*(S*S)*S⁻¹=1
    rw [←Matrix.mul_assoc,nonsing_inv_mul _ hSu,one_mul,mul_nonsing_inv _ hSu]
  have hC : (K*B*K-1).PosSemidef := by
    have hh := hBA.mul_mul_conjTranspose_same K
    rw [hKherm.eq,mul_sub,sub_mul,hconj] at hh
    exact hh
  have hCh : (K*B*K).IsHermitian := by
    simpa only [sub_add_cancel] using hC.isHermitian.add (isHermitian_one (n:=V) (α:=ℝ))
  have hd := det_ge_one (K*B*K) hCh hC
  have hone := congrArg Matrix.det hconj
  simp only [det_mul,det_one] at hd hone
  have hK0 : K.det≠0 := by
    change (S⁻¹).det≠0
    rw [det_nonsing_inv]
    exact Ring.isUnit_iff_inverse_ne_zero.mp hSu
  have hp : 0<K.det^2 := sq_pos_of_ne_zero hK0
  have hh : K.det^2*A.det≤K.det^2*B.det := by nlinarith [hd]
  exact (mul_le_mul_iff_right₀ hp).mp (by simpa only [mul_comm] using hh)

end MetricKMedianRecovery.Ellipsoid

end OAI
