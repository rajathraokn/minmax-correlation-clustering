import Polylog.BeamShape

/- Modified for this Lean 4.37 project from OpenAI's Lean math library
at 231fff3d84657fd4e36282e32c099d048bbe6b68, KMedianRecovery,
under Apache 2.0. See LICENSE-Box and REFERENCE.md. Imports narrowed,
source sections selected and combined. The exact feasibility argument
uses this project's rational minimum bound. -/

-- Source Recovery/InflationPos.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma inflation_pos (n : ℕ) (hn : 1≤n) : 0<1-1/(8*(n:ℝ)^2) := by
  have hp : (1:ℝ)≤n := by exact_mod_cast hn
  have hb : 1/(8*(n:ℝ)^2)<1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  linarith

lemma robust_scalar_growth (n : ℕ) (hn : 1≤n) :
    1+1/(2*(n:ℝ))≤(1-1/(8*(n:ℝ)^2))^(2*n)*(1+1/(n:ℝ)) := by
  have hp : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (n:ℝ)≠0 := by positivity
  have hq : 1/(8*(n:ℝ)^2)≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hb := one_add_mul_le_pow (show (-2:ℝ)≤ -(1/(8*(n:ℝ)^2)) by linarith) (2*n)
  have he : 1+(2*n:ℕ)*( -(1/(8*(n:ℝ)^2)))=1-1/(4*(n:ℝ)) := by
    push_cast
    field_simp
    ring
  have hl : 1-1/(4*(n:ℝ))≤(1-1/(8*(n:ℝ)^2))^(2*n) := by
    simpa only [he,sub_eq_add_neg] using hb
  calc
    _ ≤ (1-1/(4*(n:ℝ)))*(1+1/(n:ℝ)) := by
      have h : 0≤(n:ℝ)-1 := by linarith
      have heq : (1-1/(4*(n:ℝ)))*(1+1/(n:ℝ))-(1+1/(2*(n:ℝ)))=
          ((n:ℝ)-1)/(4*(n:ℝ)^2) := by field_simp; ring
      have hh : 0≤((n:ℝ)-1)/(4*(n:ℝ)^2) := div_nonneg h (by positivity)
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)

lemma robust_cut_det (M R : Matrix V V ℝ) (hM : M.PosDef) (u : V → ℝ)
    (hu : quad M u=1) (hn : 2≤Fintype.card V)
    (hR : (R-(1-1/(8*(Fintype.card V:ℝ)^2)) •
      ((1-1/(8*(Fintype.card V:ℝ)^2)) • cutMatrix (Fintype.card V) M u)).PosSemidef) :
    (1+1/(2*(Fintype.card V:ℝ)))*M.det≤R.det := by
  let lam : ℝ := 1-1/(8*(Fintype.card V:ℝ)^2)
  have hlam : 0<lam := inflation_pos _ (by omega)
  have hcut : (cutMatrix (Fintype.card V) M u).PosDef :=
    cutMatrix_pos _ (by exact_mod_cast (show 1<Fintype.card V by omega)) M hM u
  have hd := det_mono_posDef (lam • (lam • cutMatrix (Fintype.card V) M u)) R
    ((hcut.smul hlam).smul hlam) hR
  simp only [Matrix.det_smul] at hd
  have hg := cutMatrix_grows M hM u hu hn
  have hlg := mul_le_mul_of_nonneg_left hg (pow_nonneg hlam.le (2*Fintype.card V))
  have hs := mul_le_mul_of_nonneg_right
    (robust_scalar_growth (Fintype.card V) (by omega)) hM.det_pos.le
  have he : lam^(2*Fintype.card V)=lam^(Fintype.card V)*lam^(Fintype.card V) := by
    rw [two_mul,pow_add]
  dsimp [lam] at he ⊢
  dsimp [lam] at hlg hd
  rw [he] at hlg hs
  nlinarith

lemma robust_block_growth (n : ℕ) (hn : 1≤n) : (2:ℝ)≤(1+1/(2*(n:ℝ)))^(2*n) := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hq : (0:ℝ)≤1/(2*(n:ℝ)) := by positivity
  have hh := one_add_mul_le_pow (le_trans (show (-2:ℝ)≤0 by norm_num) hq) (2*n)
  have he : (2*n:ℕ)*(1/(2*(n:ℝ)))=1 := by push_cast; field_simp
  simpa only [he,one_add_one_eq_two] using hh

omit [DecidableEq V] in
lemma quad_le_of_sub (A B : Matrix V V ℝ) (h : (B-A).PosSemidef) (x : V → ℝ) :
    quad A x≤quad B x := by
  have hh := quad_nonneg _ h x
  rw [quad_sub_matrix] at hh
  linarith

omit [DecidableEq V] in
lemma quad_cauchy_unit (M : Matrix V V ℝ) (hM : M.PosSemidef) (u x : V → ℝ)
    (hu : quad M u=1) : (x ⬝ᵥ (M *ᵥ u))^2≤quad M x := by
  let b := x ⬝ᵥ (M *ᵥ u)
  have hh := quad_nonneg M hM (x+(-b) • u)
  rw [quad_add_scaled M hM.isHermitian,hu,bilinear_symm M hM.isHermitian u x] at hh
  change 0≤quad M x+2*(-b)*b+(-b)^2*1 at hh
  change b^2≤quad M x
  nlinarith

omit [DecidableEq V] in
lemma cutMatrix_spectral (d : ℝ) (hd : 2≤d) (M : Matrix V V ℝ) (hM : M.PosDef)
    (u : V → ℝ) (hu : quad M u=1) :
    (cutMatrix d M u-(3/4:ℝ) • M).PosSemidef ∧
    ((3:ℝ) • M-cutMatrix d M u).PosSemidef := by
  have hd0 : 0<d := by linarith
  have hc := (cutMatrix_pos d (by linarith) M hM u).isHermitian
  have hhi : (3/4:ℝ)≤(d^2-1)/d^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hlo : (d^2-1)/d^2+2*(d+1)/d^2≤3 := by
    rw [←add_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hb : 0≤2*(d+1)/d^2 := by positivity
  constructor
  · apply posSemidef_of_quad _ (hc.sub (hM.isHermitian.smul (IsSelfAdjoint.all _)))
    intro x
    have hq := quad_nonneg M hM.posSemidef x
    have hh := mul_le_mul_of_nonneg_right hhi hq
    have hp := mul_nonneg hb (sq_nonneg (x ⬝ᵥ (M *ᵥ u)))
    rw [quad_sub_matrix,quad_smul_matrix,quad_cutMatrix]
    nlinarith
  · apply posSemidef_of_quad _ ((hM.isHermitian.smul (IsSelfAdjoint.all _)).sub hc)
    intro x
    have hq := quad_nonneg M hM.posSemidef x
    have hh := mul_le_mul_of_nonneg_right hlo hq
    have hp := mul_le_mul_of_nonneg_left (quad_cauchy_unit M hM.posSemidef u x hu) hb
    rw [quad_sub_matrix,quad_smul_matrix,quad_cutMatrix]
    nlinarith

lemma inflation_bounds (d : ℝ) (hd : 1≤d) :
    (7/8:ℝ)≤1-1/(8*d^2) ∧ 1-1/(8*d^2)≤1 := by
  have he : 1/(8*d^2)≤1/8 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  constructor <;> linarith [show 0≤1/(8*d^2) by positivity]

omit [DecidableEq V] in

lemma robust_spectral (d : ℝ) (hd : 2≤d) (M R : Matrix V V ℝ) (hM : M.PosDef)
    (u : V → ℝ) (hu : quad M u=1)
    (hRlo : (R-(1-1/(8*d^2)) • ((1-1/(8*d^2)) • cutMatrix d M u)).PosSemidef)
    (hRhi : ((1-1/(8*d^2)) • cutMatrix d M u-R).PosSemidef) :
    (R-(1/2:ℝ) • M).PosSemidef ∧ ((3:ℝ) • M-R).PosSemidef := by
  let lam : ℝ := 1-1/(8*d^2)
  have hlb := inflation_bounds d (by linarith)
  have hl0 : 0≤lam := by dsimp [lam]; linarith
  have hl1 : lam≤1 := hlb.2
  have hll : (7/8:ℝ)≤lam := hlb.1
  have hcpos := cutMatrix_pos d (by linarith) M hM u
  have hRherm : R.IsHermitian := by
    have hh := hRlo.isHermitian.add ((hcpos.isHermitian.smul (IsSelfAdjoint.all (1-1/(8*d^2)))).smul (IsSelfAdjoint.all (1-1/(8*d^2))))
    simpa only [sub_add_cancel] using hh
  obtain ⟨hc1,hc2⟩ := cutMatrix_spectral d hd M hM u hu
  constructor
  · apply posSemidef_of_quad _ (hRherm.sub (hM.isHermitian.smul (IsSelfAdjoint.all _)))
    intro x
    have hh := quad_le_of_sub _ _ hRlo x
    have hcut := quad_le_of_sub _ _ hc1 x
    have hqm := quad_nonneg M hM.posSemidef x
    simp only [quad_smul_matrix] at hh hcut
    have hl2 : (1/2:ℝ)≤lam^2*(3/4) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hcut (sq_nonneg lam)
    have h2 := mul_le_mul_of_nonneg_right hl2 hqm
    rw [quad_sub_matrix,quad_smul_matrix]
    change lam* (lam*quad (cutMatrix d M u) x) ≤quad R x at hh
    nlinarith
  · apply posSemidef_of_quad _ ((hM.isHermitian.smul (IsSelfAdjoint.all _)).sub hRherm)
    intro x
    have hh := quad_le_of_sub _ _ hRhi x
    have hcut := quad_le_of_sub _ _ hc2 x
    have hqc := quad_nonneg _ hcpos.posSemidef x
    simp only [quad_smul_matrix] at hh hcut
    have h1 := mul_le_mul_of_nonneg_right hl1 hqc
    rw [quad_sub_matrix,quad_smul_matrix]
    change quad R x≤lam*quad (cutMatrix d M u) x at hh
    linarith

end MetricKMedianRecovery.Ellipsoid

end OAI

-- Source Recovery/CenterUpdate.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma cutShape_pos (d : ℝ) (hd : 1<d) (H : Matrix V V ℝ) (hH : H.PosDef)
    (a : V → ℝ) (ha : a≠0) : (cutShape d H a).PosDef := by
  rw [cutShape_inverse d hd H hH a ha]
  exact (cutMatrix_pos d hd H⁻¹ hH.inv (normalizedDual H a)).inv

noncomputable def centerUpdate (d : ℝ) (H : Matrix V V ℝ) (a c : V → ℝ) (t : ℝ) : V → ℝ :=
  c-(1/((d+1)*t)) • (H *ᵥ a)

lemma shape_center_contains (d : ℝ) (hd : 1<d) (H : Matrix V V ℝ) (hH : H.PosDef)
    (a c x : V → ℝ) (ha : a≠0) (t : ℝ)
    (htlo : Real.sqrt (quad H a)≤t) (hthi : t≤(1+1/(32*d))*Real.sqrt (quad H a))
    (hx : quad H⁻¹ (x-c)≤1) (hcut : a ⬝ᵥ (x-c)≤0) :
    quad ((1-1/(8*d^2)) • cutMatrix d H⁻¹ (normalizedDual H a))
      (x-centerUpdate d H a c t)≤1 := by
  obtain ⟨hq,hu,hv⟩ := dual_normal_properties H hH a ha
  let u := normalizedDual H a
  have hs : 0<Real.sqrt (quad H a) := Real.sqrt_pos.mpr hq
  have ht : 0<t := hs.trans_le htlo
  have hr := sqrt_ratio d (quad H a) t hd.le hq htlo hthi
  have hc : u ⬝ᵥ (H⁻¹ *ᵥ (x-c))≤0 := by
    rw [bilinear_symm _ hH.inv.isHermitian]
    change (x-c) ⬝ᵥ (H⁻¹ *ᵥ normalizedDual H a)≤0
    rw [hv,dotProduct_smul,smul_eq_mul,dotProduct_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hs.le) hcut
  have hh := approximate_center_contains d hd H⁻¹ hH.inv u (x-c) hu hx hc
    (Real.sqrt (quad H a)/t) hr.1 hr.2
  have he : x-centerUpdate d H a c t=(x-c)+((Real.sqrt (quad H a)/t)/(d+1)) • u := by
    ext i
    simp only [centerUpdate,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u,normalizedDual]
    field_simp
    ring
  rwa [he]

lemma inflatedShape_inverse (d : ℝ) (hd : 1<d) (H : Matrix V V ℝ) (hH : H.PosDef)
    (a : V → ℝ) (ha : a≠0) :
    ((1/(1-1/(8*d^2))) • cutShape d H a)⁻¹ =
      (1-1/(8*d^2)) • cutMatrix d H⁻¹ (normalizedDual H a) := by
  have hl : 0<1-1/(8*d^2) := by
    have hh := inflation_bounds d hd.le
    linarith
  rw [inv_smul_real _ (cutShape_pos d hd H hH a ha) _ (one_div_ne_zero hl.ne'),
    one_div,inv_inv,cutShape_inverse d hd H hH a ha,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (cutMatrix_pos d hd H⁻¹ hH.inv (normalizedDual H a)).det_pos.ne')]

def upperRound (Q : Matrix V V ℝ) (e : ℝ) : Matrix V V ℝ :=
  Q+((Fintype.card V:ℝ)*e) • (1 : Matrix V V ℝ)

lemma upperRound_above (A Q : Matrix V V ℝ) (hA : A.IsHermitian) (hQ : Q.IsHermitian)
    (e : ℝ) (he : 0≤e) (hentry : ∀ i j, |Q i j-A i j|≤e) :
    (upperRound Q e-A).PosSemidef := by
  apply posSemidef_of_quad _ ((hQ.add ((isHermitian_one).smul (IsSelfAdjoint.all _))).sub hA)
  intro x
  have hh := (abs_le.mp (quad_entry_perturb Q A e he hentry x)).1
  have hadd (B C : Matrix V V ℝ) : quad (B+C) x=quad B x+quad C x := by
    simp only [quad,add_mulVec,dotProduct_add]
  simp only [quad_sub_matrix,hadd,quad_smul_matrix,quad_one]
  linarith

lemma upperRound_relative (A Q : Matrix V V ℝ) (hA : A.IsHermitian) (hQ : Q.IsHermitian)
    (e m ε : ℝ) (he : 0≤e) (hε : 0≤ε)
    (hentry : ∀ i j, |Q i j-A i j|≤e)
    (hm : (A-m • (1:Matrix V V ℝ)).PosSemidef)
    (hprecision : 2*(Fintype.card V:ℝ)*e≤ε*m) :
    ((1+ε) • A-upperRound Q e).PosSemidef := by
  apply posSemidef_of_quad _ ((hA.smul (IsSelfAdjoint.all _)).sub
    (hQ.add ((isHermitian_one).smul (IsSelfAdjoint.all _))))
  intro x
  have hq := (abs_le.mp (quad_entry_perturb Q A e he hentry x)).2
  have hb := quad_nonneg _ hm x
  have hs : 0≤ sqNorm x := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [quad_sub_matrix,quad_smul_matrix,quad_one] at hb
  have hb' := mul_le_mul_of_nonneg_left (show m*sqNorm x≤quad A x by linarith) hε
  have hp := mul_le_mul_of_nonneg_right hprecision hs
  have hadd (B C : Matrix V V ℝ) : quad (B+C) x=quad B x+quad C x := by
    simp only [quad,add_mulVec,dotProduct_add]
  simp only [quad_sub_matrix,quad_smul_matrix,hadd,quad_one]
  nlinarith

lemma upperRound_pos (A Q : Matrix V V ℝ) (hA : A.PosDef) (hQ : Q.IsHermitian)
    (e : ℝ) (he : 0≤e) (hentry : ∀ i j, |Q i j-A i j|≤e) :
    (upperRound Q e).PosDef := by
  have hh := hA.add_posSemidef (upperRound_above A Q hA.isHermitian hQ e he hentry)
  have heq : A+(upperRound Q e-A)=upperRound Q e := by abel
  rwa [heq] at hh

lemma upperRound_inverse_bounds (A Q : Matrix V V ℝ) (hA : A.PosDef) (hQ : Q.IsHermitian)
    (e m ε : ℝ) (he : 0≤e) (hε : 0≤ε) (hε1 : ε<1)
    (hentry : ∀ i j, |Q i j-A i j|≤e)
    (hm : (A-m • (1:Matrix V V ℝ)).PosSemidef)
    (hprecision : 2*(Fintype.card V:ℝ)*e≤ε*m) :
    (A⁻¹-(upperRound Q e)⁻¹).PosSemidef ∧
    ((upperRound Q e)⁻¹-(1-ε) • A⁻¹).PosSemidef := by
  have hR := upperRound_pos A Q hA hQ e he hentry
  have hrel := upperRound_relative A Q hA.isHermitian hQ e m ε he hε hentry hm hprecision
  have hl : 0<1-ε := by linarith
  have hinf : ((1/(1-ε)) • A-upperRound Q e).PosSemidef := by
    apply posSemidef_of_quad _ ((hA.isHermitian.smul (IsSelfAdjoint.all _)).sub hR.isHermitian)
    intro x
    have hh := quad_nonneg _ hrel x
    have hqm := quad_nonneg A hA.posSemidef x
    have hc : 1+ε≤1/(1-ε) := (le_div_iff₀ hl).mpr (by nlinarith [sq_nonneg ε])
    have hx := mul_le_mul_of_nonneg_right hc hqm
    rw [quad_sub_matrix,quad_smul_matrix] at hh ⊢
    linarith
  constructor
  · exact inverse_antitone A _ hA hR (upperRound_above A Q hA.isHermitian hQ e he hentry)
  · have hh := inverse_antitone _ _ hR (hA.smul (one_div_pos.mpr hl)) hinf
    rw [inv_smul_real _ hA _ (one_div_ne_zero hl.ne'),one_div,inv_inv] at hh
    exact hh

def gridShape (D : ℕ) (A : Matrix V V ℚ) : Matrix V V ℚ :=
  gridMatrix D A+((Fintype.card V:ℚ)/(D:ℚ)) • (1 : Matrix V V ℚ)

lemma real_gridShape (D : ℕ) (A : Matrix V V ℚ) :
    realMatrix (gridShape D A)=upperRound (realMatrix (gridMatrix D A)) (1/(D:ℝ)) := by
  ext i j
  simp only [gridShape,realMatrix,upperRound,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
  congr 1
  rw [div_eq_mul_inv,one_div]
  congr 1
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

end MetricKMedianRecovery.Ellipsoid

end OAI

-- Source Encoding/RationalInflatedShape.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma rational_symm_of_real (A : Matrix V V ℚ) (hA : (realMatrix A).IsHermitian) : A.IsSymm := by
  have hh := (isHermitian_iff_isSymm.mp hA)
  ext i j
  exact Rat.cast_injective (hh.apply i j : (A j i:ℝ)=(A i j:ℝ))

omit [Fintype V] [DecidableEq V] in
lemma real_smul_matrix (r : ℚ) (A : Matrix V V ℚ) :
    realMatrix (r • A)=(r:ℝ) • realMatrix A := by
  ext i j
  simp only [realMatrix,Matrix.smul_apply,smul_eq_mul,Rat.cast_mul]

def rationalInflatedShape (H : Matrix V V ℚ) (a : V → ℚ) : Matrix V V ℚ :=
  (1/(1-1/(8*(Fintype.card V:ℚ)^2))) • rationalCutShape (Fintype.card V) H a

def rationalStepShape (D : ℕ) (H : Matrix V V ℚ) (a : V → ℚ) : Matrix V V ℚ :=
  gridShape D (rationalInflatedShape H a)

def rationalStepCenter (H : Matrix V V ℚ) (a c : V → ℚ) : V → ℚ :=
  c-(1/(((Fintype.card V:ℚ)+1)*rationalRootUpper (32*Fintype.card V) (rationalQuad H a))) • (H *ᵥ a)

omit [DecidableEq V] in
lemma real_inflatedShape (H : Matrix V V ℚ) (a : V → ℚ) :
    realMatrix (rationalInflatedShape H a)=
      (1/(1-1/(8*(Fintype.card V:ℝ)^2))) • cutShape (Fintype.card V) (realMatrix H) (realVector a) := by
  simp only [rationalInflatedShape,real_smul_matrix,real_cutShape,Rat.cast_div,
    Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_natCast]

omit [DecidableEq V] in
lemma real_stepCenter (H : Matrix V V ℚ) (a c : V → ℚ) :
    realVector (rationalStepCenter H a c)=centerUpdate (Fintype.card V) (realMatrix H)
      (realVector a) (realVector c) (rationalRootUpper (32*Fintype.card V) (rationalQuad H a)) := by
  have hh := real_mulVec H a
  ext i
  simp only [rationalStepCenter,realVector,centerUpdate,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast]
  congr 2
  exact congrArg (fun v : V → ℝ => v i) hh

omit [Fintype V] [DecidableEq V] in
lemma realVector_ne_zero (a : V → ℚ) (ha : a≠0) : realVector a≠0 := by
  intro he
  apply ha
  ext i
  apply Rat.cast_injective (α:=ℝ)
  simpa only [realVector,Pi.zero_apply,Rat.cast_zero] using congrFun he i

lemma stepShape_pos_bounds (D : ℕ) (hD : 0<D) (H : Matrix V V ℚ) (a : V → ℚ)
    (hn : 2≤Fintype.card V) (hH : (realMatrix H).PosDef) (ha : a≠0) (m : ℝ)
    (hm : (realMatrix (rationalInflatedShape H a)-m • (1:Matrix V V ℝ)).PosSemidef)
    (hprecision : 2*(Fintype.card V:ℝ)/(D:ℝ)≤(1/(8*(Fintype.card V:ℝ)^2))*m) :
    (realMatrix (rationalStepShape D H a)).PosDef ∧
    ((realMatrix (rationalInflatedShape H a))⁻¹-(realMatrix (rationalStepShape D H a))⁻¹).PosSemidef ∧
    ((realMatrix (rationalStepShape D H a))⁻¹-
      (1-1/(8*(Fintype.card V:ℝ)^2)) • (realMatrix (rationalInflatedShape H a))⁻¹).PosSemidef := by
  have hn' : 1<(Fintype.card V:ℝ) := by exact_mod_cast (show 1<Fintype.card V by omega)
  have hp : (realMatrix (rationalInflatedShape H a)).PosDef := by
    rw [real_inflatedShape]
    exact (cutShape_pos _ hn' _ hH _ (realVector_ne_zero a ha)).smul
      (one_div_pos.mpr (inflation_pos _ (by omega)))
  have hsym := realMatrix_symm _ (gridMatrix_symm D _ (rational_symm_of_real _ hp.isHermitian))
  have herr := gridMatrix_error D hD (rationalInflatedShape H a)
  have hh := upperRound_inverse_bounds _ _ hp hsym (1/(D:ℝ)) m (1/(8*(Fintype.card V:ℝ)^2))
    (by positivity) (by positivity) (by linarith [inflation_pos (Fintype.card V) (by omega)]) herr hm
    (by simpa only [div_eq_mul_inv,one_mul] using hprecision)
  have hpos := upperRound_pos _ _ hp hsym (1/(D:ℝ)) (by positivity) herr
  rw [rationalStepShape,real_gridShape]
  exact ⟨hpos,hh⟩

lemma rational_step_contains (D : ℕ) (hD : 0<D) (H : Matrix V V ℚ) (a c : V → ℚ)
    (hn : 2≤Fintype.card V) (hH : (realMatrix H).PosDef) (ha : a≠0)
    (x : V → ℝ) (hx : quad (realMatrix H)⁻¹ (x-realVector c)≤1)
    (hcut : realVector a ⬝ᵥ (x-realVector c)≤0) :
    quad (realMatrix (rationalStepShape D H a))⁻¹
      (x-realVector (rationalStepCenter H a c))≤1 := by
  have hn' : 1<(Fintype.card V:ℝ) := by exact_mod_cast (show 1<Fintype.card V by omega)
  have hq : 0<(rationalQuad H a:ℝ) := by
    rw [real_quad]
    exact (dual_normal_properties _ hH _ (realVector_ne_zero a ha)).1
  have hr := rationalRootUpper_bounds (32*Fintype.card V) (by omega) (rationalQuad H a)
    ((Rat.cast_pos (K:=ℝ)).mp hq)
  have hrr : (32*Fintype.card V:ℕ)=(32:ℝ)*(Fintype.card V:ℝ) := by push_cast; rfl
  rw [hrr,real_quad] at hr
  have hc := shape_center_contains _ hn' _ hH _ (realVector c) x (realVector_ne_zero a ha)
    _ hr.1 hr.2 hx hcut
  have hA : (realMatrix (rationalInflatedShape H a)).PosDef := by
    rw [real_inflatedShape]
    exact (cutShape_pos _ hn' _ hH _ (realVector_ne_zero a ha)).smul
      (one_div_pos.mpr (inflation_pos _ (by omega)))
  have hsym := realMatrix_symm _ (gridMatrix_symm D _ (rational_symm_of_real _ hA.isHermitian))
  have herr := gridMatrix_error D hD (rationalInflatedShape H a)
  have hR := upperRound_pos _ _ hA hsym _ (by positivity) herr
  have ho := inverse_antitone _ _ hA hR (upperRound_above _ _ hA.isHermitian hsym _ (by positivity) herr)
  rw [←real_gridShape] at ho
  have hh := quad_le_of_sub _ _ ho (x-realVector (rationalStepCenter H a c))
  rw [real_inflatedShape,inflatedShape_inverse _ hn' _ hH _ (realVector_ne_zero a ha),real_stepCenter] at hh
  simpa only [rationalStepShape,real_stepCenter] using hh.trans hc

lemma rational_step_growth (D : ℕ) (hD : 0<D) (H : Matrix V V ℚ) (a : V → ℚ)
    (hn : 2≤Fintype.card V) (hH : (realMatrix H).PosDef) (ha : a≠0) (m : ℝ)
    (hm : (realMatrix (rationalInflatedShape H a)-m • (1:Matrix V V ℝ)).PosSemidef)
    (hprecision : 2*(Fintype.card V:ℝ)/(D:ℝ)≤(1/(8*(Fintype.card V:ℝ)^2))*m) :
    (1+1/(2*(Fintype.card V:ℝ)))*(realMatrix H)⁻¹.det≤
      (realMatrix (rationalStepShape D H a))⁻¹.det := by
  have hn' : 1<(Fintype.card V:ℝ) := by exact_mod_cast (show 1<Fintype.card V by omega)
  have hh := (stepShape_pos_bounds D hD H a hn hH ha m hm hprecision).2.2
  rw [real_inflatedShape,inflatedShape_inverse _ hn' _ hH _ (realVector_ne_zero a ha)] at hh
  exact robust_cut_det _ _ hH.inv _ (dual_normal_properties _ hH _ (realVector_ne_zero a ha)).2.1 hn hh

end MetricKMedianRecovery.Ellipsoid

end OAI
