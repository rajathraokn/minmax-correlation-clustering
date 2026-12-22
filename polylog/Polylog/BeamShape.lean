import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Polylog.BeamCut

/- Modified for this Lean 4.37 project from OpenAI's Lean math library
at 231fff3d84657fd4e36282e32c099d048bbe6b68, KMedianRecovery,
under Apache 2.0. See LICENSE-Box and REFERENCE.md. Imports narrowed,
source sections selected and combined. The exact feasibility argument
uses this project's rational minimum bound. -/

-- Source Recovery/SqNorm.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid

section
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

def sqNorm (x : V → ℝ) : ℝ := ∑ i, (x i)^2

lemma quad_one (x : V → ℝ) : quad (1 : Matrix V V ℝ) x=sqNorm x := by
  simp only [quad,one_mulVec,dotProduct,sqNorm,pow_two]

omit [DecidableEq V] in
lemma quad_sub_matrix (A B : Matrix V V ℝ) (x : V → ℝ) :
    quad (A-B) x=quad A x-quad B x := by simp [quad,sub_mulVec,dotProduct_sub]

omit [DecidableEq V] in
lemma quad_entry_perturb (A B : Matrix V V ℝ) (e : ℝ) (he : 0≤e)
    (hentry : ∀ i j, |A i j-B i j|≤e) (x : V → ℝ) :
    |quad A x-quad B x|≤(Fintype.card V:ℝ)*e*sqNorm x := by
  have hc : (∑ i, |x i|)^2≤(Fintype.card V:ℝ)*sqNorm x := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (fun _ => (1:ℝ))
      (fun i => |x i|)
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      sq_abs,sqNorm] using hh
  rw [←quad_sub_matrix]
  change |∑ i, x i * ∑ j, (A i j-B i j)*x j| ≤ _
  calc
    _ ≤ ∑ i, |x i * ∑ j, (A i j-B i j)*x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |x i| * |∑ j, (A i j-B i j)*x j| := by simp only [abs_mul]
    _ ≤ ∑ i, |x i| * (∑ j, e * |x j|) := by
      gcongr with i hi
      calc
        _ ≤ ∑ j, |(A i j-B i j)*x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by apply Finset.sum_le_sum; intro j _; rw [abs_mul]; gcongr; exact hentry i j
    _ = e*(∑ i, |x i|)^2 := by rw [←Finset.mul_sum,←Finset.sum_mul]; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hc he]

omit [DecidableEq V] in
lemma posSemidef_of_quad (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (h : ∀ x, 0≤quad M x) : M.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  exact ⟨hM,by simpa only [star_trivial,quad] using h⟩

def lowerRound (Q : Matrix V V ℝ) (e : ℝ) : Matrix V V ℝ :=
  Q-((Fintype.card V:ℝ)*e) • (1 : Matrix V V ℝ)

lemma lowerRound_bounds (A Q : Matrix V V ℝ) (hA : A.IsHermitian) (hQ : Q.IsHermitian)
    (e : ℝ) (he : 0≤e) (hentry : ∀ i j, |Q i j-A i j|≤e) :
    (A-lowerRound Q e).PosSemidef ∧
    (lowerRound Q e-(A-((2*(Fintype.card V:ℝ)*e) • (1 : Matrix V V ℝ)))).PosSemidef := by
  have hL : (lowerRound Q e).IsHermitian := hQ.sub ((isHermitian_one).smul (IsSelfAdjoint.all _))
  have hlow : (A-(2*(Fintype.card V:ℝ)*e) • (1:Matrix V V ℝ)).IsHermitian :=
    hA.sub ((isHermitian_one).smul (IsSelfAdjoint.all _))
  constructor
  · apply posSemidef_of_quad _ (hA.sub hL)
    intro x
    have hh := (abs_le.mp (quad_entry_perturb Q A e he hentry x)).2
    simp only [quad_sub_matrix,lowerRound,quad_smul_matrix,quad_one]
    linarith
  · apply posSemidef_of_quad _ (hL.sub hlow)
    intro x
    have hh := (abs_le.mp (quad_entry_perturb Q A e he hentry x)).1
    simp only [quad_sub_matrix,lowerRound,quad_smul_matrix,quad_one]
    linarith

lemma lowerRound_relative (A Q : Matrix V V ℝ) (hA : A.IsHermitian) (hQ : Q.IsHermitian)
    (e m ε : ℝ) (he : 0≤e) (hε : 0≤ε)
    (hentry : ∀ i j, |Q i j-A i j|≤e)
    (hm : (A-m • (1:Matrix V V ℝ)).PosSemidef)
    (hprecision : 2*(Fintype.card V:ℝ)*e≤ε*m) :
    (lowerRound Q e-(1-ε) • A).PosSemidef := by
  apply posSemidef_of_quad _ ((hQ.sub ((isHermitian_one).smul (IsSelfAdjoint.all _))).sub (hA.smul (IsSelfAdjoint.all _)))
  intro x
  have hq := (abs_le.mp (quad_entry_perturb Q A e he hentry x)).1
  have hb := quad_nonneg _ hm x
  have hs : 0≤ sqNorm x := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [quad_sub_matrix,quad_smul_matrix,quad_one] at hb
  have hb' := mul_le_mul_of_nonneg_left (show m*sqNorm x≤quad A x by linarith) hε
  have hp := mul_le_mul_of_nonneg_right hprecision hs
  simp only [quad_sub_matrix,quad_smul_matrix,quad_one]
  nlinarith

lemma lowerRound_pos (A Q : Matrix V V ℝ) (hA : A.PosDef) (hQ : Q.IsHermitian)
    (e m ε : ℝ) (he : 0≤e) (hε : 0≤ε) (hε1 : ε<1)
    (hentry : ∀ i j, |Q i j-A i j|≤e)
    (hm : (A-m • (1:Matrix V V ℝ)).PosSemidef)
    (hprecision : 2*(Fintype.card V:ℝ)*e≤ε*m) : (lowerRound Q e).PosDef := by
  have hrel := lowerRound_relative A Q hA.isHermitian hQ e m ε he hε hentry hm hprecision
  have hh := (hA.smul (show 0<1-ε by linarith)).add_posSemidef hrel
  have heq : (1-ε) • A+(lowerRound Q e-(1-ε) • A)=lowerRound Q e := by abel
  rwa [heq] at hh

lemma lowerRound_det (A Q : Matrix V V ℝ) (hA : A.PosDef) (hQ : Q.IsHermitian)
    (e m ε : ℝ) (he : 0≤e) (hε : 0≤ε) (hε1 : ε<1)
    (hentry : ∀ i j, |Q i j-A i j|≤e)
    (hm : (A-m • (1:Matrix V V ℝ)).PosSemidef)
    (hprecision : 2*(Fintype.card V:ℝ)*e≤ε*m) :
    (1-ε)^(Fintype.card V)*A.det≤(lowerRound Q e).det := by
  have hh := det_mono_posDef ((1-ε) • A) (lowerRound Q e)
    (hA.smul (show 0<1-ε by linarith))
    (lowerRound_relative A Q hA.isHermitian hQ e m ε he hε hentry hm hprecision)
  simpa only [Matrix.det_smul,smul_eq_mul] using hh

end

open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma posDef_mul_inverse_vec (A : Matrix V V ℝ) (hA : A.PosDef) (x : V → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ x)=x := by
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),one_mulVec]

lemma quad_inverse_vec (A : Matrix V V ℝ) (hA : A.PosDef) (x : V → ℝ) :
    quad A (A⁻¹ *ᵥ x)=quad A⁻¹ x := by
  unfold quad
  rw [posDef_mul_inverse_vec A hA x,dotProduct_comm]

lemma inverse_antitone (A B : Matrix V V ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hBA : (B-A).PosSemidef) : (A⁻¹-B⁻¹).PosSemidef := by
  apply posSemidef_of_quad _ (hA.inv.isHermitian.sub hB.inv.isHermitian)
  intro x
  have hh := quad_nonneg A hA.posSemidef ((A⁻¹ *ᵥ x)+(-1:ℝ) • (B⁻¹ *ᵥ x))
  rw [quad_add_scaled A hA.isHermitian,quad_inverse_vec A hA x] at hh
  rw [posDef_mul_inverse_vec A hA x,dotProduct_comm (B⁻¹ *ᵥ x) x] at hh
  change 0≤quad A⁻¹ x+2*(-1)*quad B⁻¹ x+(-1)^2*quad A (B⁻¹ *ᵥ x) at hh
  have hb := quad_nonneg _ hBA (B⁻¹ *ᵥ x)
  rw [quad_sub_matrix,quad_inverse_vec B hB x] at hb
  rw [quad_sub_matrix]
  nlinarith

lemma inv_smul_real (A : Matrix V V ℝ) (hA : A.PosDef) (t : ℝ) (ht : t≠0) :
    (t • A)⁻¹=t⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    mul_inv_cancel₀ ht,one_smul]

end MetricKMedianRecovery.Ellipsoid

end OAI

-- Source Strictness/NormalizedDual.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma hermitian_vecMul (H : Matrix V V ℝ) (hH : H.IsHermitian) (a : V → ℝ) :
    a ᵥ* H=H *ᵥ a := by
  have ht : Hᵀ=H := (isHermitian_iff_isSymm.mp hH).eq
  simpa only [ht] using (vecMul_transpose H a)

lemma rank_one_shape_inverse (H : Matrix V V ℝ) (hH : H.PosDef) (a : V → ℝ)
    (c : ℝ) (hc : 1+c*quad H a≠0) :
    (H⁻¹+c • vecMulVec a a)⁻¹=
      H-(c/(1+c*quad H a)) • vecMulVec (H *ᵥ a) (H *ᵥ a) := by
  apply Matrix.inv_eq_right_inv
  have hv : H⁻¹ *ᵥ (H *ᵥ a)=a := by
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),one_mulVec]
  rw [mul_sub,add_mul,add_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
    mul_vecMulVec,hv,vecMulVec_mul,hermitian_vecMul H hH.isHermitian a,
    vecMulVec_mul_vecMulVec,vecMulVec_smul,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  unfold quad at hc ⊢
  field_simp
  ring

noncomputable def normalizedDual (H : Matrix V V ℝ) (a : V → ℝ) : V → ℝ :=
  (1/Real.sqrt (quad H a)) • (H *ᵥ a)

lemma dual_normal_properties (H : Matrix V V ℝ) (hH : H.PosDef) (a : V → ℝ) (ha : a≠0) :
    0<quad H a ∧ quad H⁻¹ (normalizedDual H a)=1 ∧
    H⁻¹ *ᵥ normalizedDual H a=(1/Real.sqrt (quad H a)) • a := by
  have hq : 0<quad H a := by
    simpa only [quad,star_trivial] using hH.dotProduct_mulVec_pos ha
  have hs : Real.sqrt (quad H a)≠0 := (Real.sqrt_pos.2 hq).ne'
  have hv : H⁻¹ *ᵥ (H *ᵥ a)=a := by
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),one_mulVec]
  refine ⟨hq,?_,?_⟩
  · rw [normalizedDual,quad_smul_vec]
    have he : quad H⁻¹ (H *ᵥ a)=quad H a := by
      unfold quad
      rw [hv,dotProduct_comm]
    rw [he,div_pow,one_pow,Real.sq_sqrt hq.le]
    field_simp
  · simp only [normalizedDual,mulVec_smul,hv]

noncomputable def cutShape (d : ℝ) (H : Matrix V V ℝ) (a : V → ℝ) : Matrix V V ℝ :=
  (d^2/(d^2-1)) • (H-(2/((d+1)*quad H a)) • vecMulVec (H *ᵥ a) (H *ᵥ a))

lemma cutShape_inverse (d : ℝ) (hd : 1<d) (H : Matrix V V ℝ) (hH : H.PosDef)
    (a : V → ℝ) (ha : a≠0) :
    cutShape d H a=(cutMatrix d H⁻¹ (normalizedDual H a))⁻¹ := by
  obtain ⟨hq,hu,hv⟩ := dual_normal_properties H hH a ha
  have hd0 : d≠0 := by linarith
  have hdm : d-1≠0 := by linarith
  have hdp : d+1≠0 := by linarith
  have hds : d^2-1≠0 := by nlinarith
  have hs : Real.sqrt (quad H a)≠0 := (Real.sqrt_pos.2 hq).ne'
  have he : cutMatrix d H⁻¹ (normalizedDual H a)=
      ((d^2-1)/d^2) • (H⁻¹+(2/((d-1)*quad H a)) • vecMulVec a a) := by
    unfold cutMatrix
    rw [hv,smul_vecMulVec,vecMulVec_smul,smul_smul,smul_smul,smul_add,smul_smul]
    congr 1
    congr 1
    have hs2 := Real.sq_sqrt hq.le
    field_simp
    nlinarith
  have hc : 1+2/((d-1)*quad H a)*quad H a≠0 := by
    have hh : 1+2/((d-1)*quad H a)*quad H a=(d+1)/(d-1) := by field_simp; ring
    rw [hh]
    exact div_ne_zero hdp hdm
  have hinner : (H⁻¹+(2/((d-1)*quad H a)) • vecMulVec a a).PosDef := by
    have hp := cutMatrix_pos d hd H⁻¹ hH.inv (normalizedDual H a)
    rw [he] at hp
    have hscale : (0:ℝ)<d^2/(d^2-1) := div_pos (by positivity) (by nlinarith)
    have hh := hp.smul hscale
    have hid : d^2/(d^2-1)*((d^2-1)/d^2)=(1:ℝ) := by field_simp
    simpa only [smul_smul,hid,one_smul] using hh
  rw [he,inv_smul_real _ hinner _ (div_ne_zero hds (pow_ne_zero _ hd0)),
    rank_one_shape_inverse H hH a _ hc]
  have hcoeff : 2/((d+1)*quad H a) =
      (2/((d-1)*quad H a))/(1+2/((d-1)*quad H a)*quad H a) := by
    apply (eq_div_iff hc).mpr
    field_simp
    ring
  simp only [cutShape,inv_div,hcoeff]

end MetricKMedianRecovery.Ellipsoid

end OAI

-- Source Recovery/GridFloor.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid

section
open Matrix
open scoped Matrix
variable {V : Type*}

def gridFloor (D : ℕ) (q : ℚ) : ℚ := (⌊(D:ℚ)*q⌋:ℚ)/(D:ℚ)

def realMatrix (A : Matrix V V ℚ) : Matrix V V ℝ := fun i j => (A i j:ℝ)

def gridMatrix (D : ℕ) (A : Matrix V V ℚ) : Matrix V V ℚ := fun i j => gridFloor D (A i j)

lemma gridFloor_bounds (D : ℕ) (hD : 0<D) (q : ℚ) :
    q-1/(D:ℚ)≤gridFloor D q ∧ gridFloor D q≤q := by
  have hDp : 0<(D:ℚ) := by exact_mod_cast hD
  have hlo := Int.floor_le ((D:ℚ)*q)
  have hhi := Int.lt_floor_add_one ((D:ℚ)*q)
  constructor
  · apply (le_div_iff₀ hDp).mpr
    have he : (q-1/(D:ℚ))*(D:ℚ)=(D:ℚ)*q-1 := by field_simp
    rw [he]
    linarith
  · apply (div_le_iff₀ hDp).mpr
    simpa only [mul_comm] using hlo

lemma gridFloor_error (D : ℕ) (hD : 0<D) (q : ℚ) :
    |(gridFloor D q:ℝ)-(q:ℝ)|≤1/(D:ℝ) := by
  have hh := gridFloor_bounds D hD q
  have h : |gridFloor D q-q|≤1/(D:ℚ) := by
    apply abs_le.mpr
    constructor <;> linarith [show (0:ℚ)≤1/(D:ℚ) by positivity]
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hr

lemma realMatrix_symm (A : Matrix V V ℚ) (hA : A.IsSymm) : (realMatrix A).IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  ext i j
  exact congrArg (fun q : ℚ => (q:ℝ)) (hA.apply i j)

lemma gridMatrix_symm (D : ℕ) (A : Matrix V V ℚ) (hA : A.IsSymm) :
    (gridMatrix D A).IsSymm := by
  ext i j
  exact congrArg (gridFloor D) (hA.apply i j)

lemma gridMatrix_error (D : ℕ) (hD : 0<D) (A : Matrix V V ℚ) :
    ∀ i j, |realMatrix (gridMatrix D A) i j-realMatrix A i j|≤1/(D:ℝ) := by
  intro i j
  exact gridFloor_error D hD (A i j)

lemma gridFloor_numerator_bound (D : ℕ) (hD : 0<D) (q : ℚ) (H : ℚ) (hH : |q|≤H) :
    |(⌊(D:ℚ)*q⌋:ℚ)|≤(D:ℚ)*H+1 := by
  have hDp : 0≤(D:ℚ) := by positivity
  have hq := abs_le.mp hH
  have hlo := Int.floor_le ((D:ℚ)*q)
  have hhi := Int.lt_floor_add_one ((D:ℚ)*q)
  have hm := mul_le_mul_of_nonneg_left hq.1 hDp
  have hp := mul_le_mul_of_nonneg_left hq.2 hDp
  apply abs_le.mpr
  constructor <;> nlinarith

end

def sqrtUpperFraction (p q D : ℕ) : ℚ :=
  ((Nat.sqrt (p*q*D^2)+1 : ℕ):ℚ)/((q*D:ℕ):ℚ)

lemma sqrtUpperFraction_bounds (p q D : ℕ) (hp : 0<p) (hq : 0<q) (hD : 0<D) :
    Real.sqrt ((p:ℝ)/(q:ℝ)) ≤ (sqrtUpperFraction p q D:ℝ) ∧
    (sqrtUpperFraction p q D:ℝ) ≤ (1+1/(D:ℝ))*Real.sqrt ((p:ℝ)/(q:ℝ)) := by
  let w := Real.sqrt ((p:ℝ)/(q:ℝ))
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hDR : 0<(D:ℝ) := by exact_mod_cast hD
  have hw : 0≤w := Real.sqrt_nonneg _
  have hw2 : w^2=(p:ℝ)/(q:ℝ) := Real.sq_sqrt (div_nonneg hpR.le hqR.le)
  have hf : ((q:ℝ)*(D:ℝ)*w)^2=(p:ℝ)*(q:ℝ)*(D:ℝ)^2 := by
    rw [mul_pow,mul_pow,hw2]
    field_simp
  let k := Nat.sqrt (p*q*D^2)
  have hk2 : (k:ℝ)^2≤(p:ℝ)*(q:ℝ)*(D:ℝ)^2 := by
    exact_mod_cast Nat.sqrt_le' (p*q*D^2)
  have hks : (p:ℝ)*(q:ℝ)*(D:ℝ)^2<((k:ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (p*q*D^2)
  have hkw : (k:ℝ)≤(q:ℝ)*(D:ℝ)*w := by
    have : 0≤(q:ℝ)*(D:ℝ)*w := by positivity
    nlinarith
  have hwk : (q:ℝ)*(D:ℝ)*w≤(k:ℝ)+1 := by
    have : 0≤(k:ℝ) := by positivity
    nlinarith
  have hqw : 1≤(q:ℝ)*w := by
    have hp1 : (1:ℝ)≤p := by exact_mod_cast hp
    have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
    have hab : (1:ℝ)≤(p:ℝ)*(q:ℝ) := by nlinarith
    have hs : ((q:ℝ)*w)^2=(p:ℝ)*(q:ℝ) := by rw [mul_pow,hw2]; field_simp
    have : 0≤(q:ℝ)*w := by positivity
    nlinarith
  have he : (sqrtUpperFraction p q D:ℝ)=((k:ℝ)+1)/((q:ℝ)*(D:ℝ)) := by
    simp [sqrtUpperFraction,k]
  rw [he]
  constructor
  · apply (le_div_iff₀ (mul_pos hqR hDR)).mpr
    nlinarith [hwk]
  · apply (div_le_iff₀ (mul_pos hqR hDR)).mpr
    have hh : ((1+1/(D:ℝ))*w)*((q:ℝ)*(D:ℝ))=(q:ℝ)*(D:ℝ)*w+(q:ℝ)*w := by
      field_simp
    rw [hh]
    linarith

end MetricKMedianRecovery.Ellipsoid

end OAI

-- Source Recovery/RealVector.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid

section
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

def realVector (x : V → ℚ) : V → ℝ := fun i => (x i:ℝ)

def rationalQuad (H : Matrix V V ℚ) (a : V → ℚ) : ℚ := a ⬝ᵥ (H *ᵥ a)

def rationalCutShape (d : ℚ) (H : Matrix V V ℚ) (a : V → ℚ) : Matrix V V ℚ :=
  (d^2/(d^2-1)) • (H-(2/((d+1)*rationalQuad H a)) • vecMulVec (H *ᵥ a) (H *ᵥ a))

def rationalRootUpper (D : ℕ) (q : ℚ) : ℚ := sqrtUpperFraction q.num.natAbs q.den D

lemma rationalRootUpper_bounds (D : ℕ) (hD : 0<D) (q : ℚ) (hq : 0<q) :
    Real.sqrt (q:ℝ) ≤ (rationalRootUpper D q:ℝ) ∧
    (rationalRootUpper D q:ℝ) ≤ (1+1/(D:ℝ))*Real.sqrt (q:ℝ) := by
  have hn := Rat.num_pos.mpr hq
  have hp : 0<q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hn)
  have hc : (q.num.natAbs:ℤ)=q.num := Int.natAbs_of_nonneg hn.le
  have he : ((q.num.natAbs:ℚ)/(q.den:ℚ))=q := by
    rw [←Int.cast_natCast,hc,q.num_div_den]
  have her : (q.num.natAbs:ℝ)/(q.den:ℝ)=(q:ℝ) := by
    have hh := congrArg (fun z : ℚ => (z:ℝ)) he
    simpa only [Rat.cast_div,Rat.cast_natCast] using hh
  have hh := sqrtUpperFraction_bounds q.num.natAbs q.den D hp q.pos hD
  simpa only [her,rationalRootUpper] using hh

omit [DecidableEq V] in
lemma real_mulVec (H : Matrix V V ℚ) (x : V → ℚ) :
    realVector (H *ᵥ x)=realMatrix H *ᵥ realVector x := by
  ext i
  simp only [realVector,realMatrix,mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul]

omit [DecidableEq V] in
lemma real_quad (H : Matrix V V ℚ) (x : V → ℚ) :
    (rationalQuad H x:ℝ)=quad (realMatrix H) (realVector x) := by
  simp only [rationalQuad,quad,realVector,realMatrix,mulVec,dotProduct,
    Rat.cast_sum,Rat.cast_mul]

omit [DecidableEq V] in
lemma real_cutShape (d : ℚ) (H : Matrix V V ℚ) (a : V → ℚ) :
    realMatrix (rationalCutShape d H a)=cutShape (d:ℝ) (realMatrix H) (realVector a) := by
  have hm := real_mulVec H a
  ext i j
  simp only [realMatrix,rationalCutShape,cutShape,Matrix.smul_apply,smul_eq_mul,
    Matrix.sub_apply,vecMulVec_apply,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,
    Rat.cast_one,Rat.cast_ofNat,Rat.cast_add,real_quad]
  rw [←hm]
  rfl

lemma sqrt_ratio (d q t : ℝ) (hd : 1≤d) (hq : 0<q)
    (htlo : Real.sqrt q≤t) (hthi : t≤(1+1/(32*d))*Real.sqrt q) :
    1-1/(32*d)≤Real.sqrt q/t ∧ Real.sqrt q/t≤1 := by
  have hs : 0<Real.sqrt q := Real.sqrt_pos.2 hq
  have ht : 0<t := hs.trans_le htlo
  have hδ : 0≤1/(32*d) := by positivity
  have hδ1 : 1/(32*d)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  constructor
  · apply (le_div_iff₀ ht).mpr
    have hh := mul_le_mul_of_nonneg_left hthi (show 0≤1-1/(32*d) by linarith)
    have he : (1-1/(32*d))*((1+1/(32*d))*Real.sqrt q) =
        (1-(1/(32*d))^2)*Real.sqrt q := by ring
    rw [he] at hh
    have hz := mul_nonneg (sq_nonneg (1/(32*d))) hs.le
    nlinarith
  · exact (div_le_one ht).mpr htlo

end

open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma quad_single (M : Matrix V V ℝ) (i : V) : quad M (Pi.single i 1)=M i i := by
  simp [quad]

lemma entry_bound_of_diagonal (M : Matrix V V ℝ) (hM : M.PosSemidef) (K : ℝ)
    (hdiag : ∀ i, M i i≤K) : ∀ i j, |M i j|≤K := by
  intro i j
  have he : (Pi.single j 1) ⬝ᵥ (M *ᵥ (Pi.single i 1))=M i j := by
    simp only [single_one_dotProduct,mulVec_single_one]
    exact (isHermitian_iff_isSymm.mp hM.isHermitian).apply _ _
  have hp := quad_nonneg M hM ((Pi.single i 1)+(1:ℝ) • (Pi.single j 1))
  have hm := quad_nonneg M hM ((Pi.single i 1)+(-1:ℝ) • (Pi.single j 1))
  rw [quad_add_scaled M hM.isHermitian,quad_single,quad_single,he] at hp hm
  exact abs_le.mpr ⟨by linarith [hdiag i,hdiag j],by linarith [hdiag i,hdiag j]⟩

lemma det_bound_of_diameters (M : Matrix V V ℝ) (hM : M.PosDef)
    (z : V → ℝ) (r : ℝ) (hr : 0<r)
    (hball : ∀ i, quad M (z+r • Pi.single i 1)≤1 ∧
      quad M (z+(-r) • Pi.single i 1)≤1) :
    M.det ≤ (Fintype.card V).factorial * (1/r^2)^(Fintype.card V) := by
  have hdiag (i : V) : M i i≤1/r^2 := by
    have hh := hball i
    rw [quad_add_scaled M hM.isHermitian,quad_single] at hh
    rw [quad_add_scaled M hM.isHermitian,quad_single] at hh
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    nlinarith [quad_nonneg M hM.posSemidef z]
  have he := entry_bound_of_diagonal M hM.posSemidef (1/r^2) hdiag
  have hd := Matrix.det_le (abv:=AbsoluteValue.abs) he
  simpa only [AbsoluteValue.abs_apply,abs_of_pos hM.det_pos,nsmul_eq_mul] using hd

lemma cutMatrix_grows (M : Matrix V V ℝ) (hM : M.PosDef) (u : V → ℝ)
    (hu : quad M u=1) (hn : 2≤Fintype.card V) :
    (1+1/(Fintype.card V:ℝ))*M.det ≤ (cutMatrix (Fintype.card V) M u).det := by
  rw [cutMatrix_det _ (by exact_mod_cast (show 1<Fintype.card V by omega)) M hM u hu]
  have hh := mul_le_mul_of_nonneg_right (determinant_growth (Fintype.card V) hn) hM.det_pos.le
  simpa only [mul_div_assoc] using hh

lemma block_growth (n : ℕ) (hn : 1≤n) : (2:ℝ)≤(1+1/(n:ℝ))^n := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hq : (0:ℝ)≤1/(n:ℝ) := by positivity
  have hh := one_add_mul_le_pow (le_trans (show (-2:ℝ)≤0 by norm_num) hq) n
  simpa only [mul_one_div_cancel hn0,one_add_one_eq_two] using hh

lemma sequence_growth (M : ℕ → Matrix V V ℝ) (u : ℕ → V → ℝ)
    (hpos : ∀ t, (M t).PosDef) (hunit : ∀ t, quad (M t) (u t)=1)
    (hstep : ∀ t, M (t+1)=cutMatrix (Fintype.card V) (M t) (u t))
    (hn : 2≤Fintype.card V) (t : ℕ) :
    (1+1/(Fintype.card V:ℝ))^t*(M 0).det ≤ (M t).det := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hbase : 0≤1+1/(Fintype.card V:ℝ) := by positivity
    calc
      _ = (1+1/(Fintype.card V:ℝ))*
          ((1+1/(Fintype.card V:ℝ))^t*(M 0).det) := by rw [pow_succ]; ring
      _ ≤ (1+1/(Fintype.card V:ℝ))*(M t).det := mul_le_mul_of_nonneg_left ih hbase
      _ ≤ _ := by rw [hstep]; exact cutMatrix_grows (M t) (hpos t) (u t) (hunit t) hn

end MetricKMedianRecovery.Ellipsoid

end OAI
