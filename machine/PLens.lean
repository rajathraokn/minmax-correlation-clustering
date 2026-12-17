/-
Modified file. This module contains code from OpenAI's Lean library
https://github.com/openai/math (commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
directory lean/OAI/Combinatorics/KMedianRecovery/), licensed under the Apache
License 2.0; see machine/LICENSE-OpenAI-Math. The upstream code was changed for
this release: whole files or excerpts were concatenated into this module, in some
modules together with project code, and ported from Lean 4.34.1 / Mathlib d13f23b
to Lean 4.20.1 / Mathlib 5c0c94b by mechanical rewriting. machine/README.md
describes the changes, and machine/PROVENANCE.json lists the upstream files.
-/
import PIris
open CorrelationClustering.Astra.UnitBox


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
    (iris_positive (iris_positive hcut hlam) hlam) hR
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
  · apply posSemidef_of_quad _ (hc.sub (iris_herm hM.isHermitian _))
    intro x
    have hq := quad_nonneg M hM.posSemidef x
    have hh := mul_le_mul_of_nonneg_right hhi hq
    have hp := mul_nonneg hb (sq_nonneg (x ⬝ᵥ (M *ᵥ u)))
    rw [quad_sub_matrix,quad_smul_matrix,quad_cutMatrix]
    nlinarith
  · apply posSemidef_of_quad _ ((iris_herm hM.isHermitian _).sub hc)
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
    have hh := hRlo.isHermitian.add (iris_herm (iris_herm hcpos.isHermitian (1-1/(8*d^2))) (1-1/(8*d^2)))
    simpa only [sub_add_cancel] using hh
  obtain ⟨hc1,hc2⟩ := cutMatrix_spectral d hd M hM u hu
  constructor
  · apply posSemidef_of_quad _ (hRherm.sub (iris_herm hM.isHermitian _))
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
    rw [mul_assoc] at h2
    rw [← mul_assoc,← pow_two] at hh
    exact sub_nonneg.mpr (h2.trans (h1.trans hh))
  · apply posSemidef_of_quad _ ((iris_herm hM.isHermitian _).sub hRherm)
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
  apply posSemidef_of_quad _ ((hQ.add (iris_herm isHermitian_one _)).sub hA)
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
  apply posSemidef_of_quad _ ((iris_herm hA _).sub
    (hQ.add (iris_herm isHermitian_one _)))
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
    apply posSemidef_of_quad _ ((iris_herm hA.isHermitian _).sub hR.isHermitian)
    intro x
    have hh := quad_nonneg _ hrel x
    have hqm := quad_nonneg A hA.posSemidef x
    have hc : 1+ε≤1/(1-ε) := (le_div_iff₀ hl).mpr (by nlinarith [sq_nonneg ε])
    have hx := mul_le_mul_of_nonneg_right hc hqm
    rw [quad_sub_matrix,quad_smul_matrix] at hh ⊢
    linarith
  constructor
  · exact inverse_antitone A _ hA hR (upperRound_above A Q hA.isHermitian hQ e he hentry)
  · have hh := inverse_antitone _ _ hR (iris_positive hA (one_div_pos.mpr hl)) hinf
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


namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma rational_symm_of_real (A : Matrix V V ℚ) (hA : (realMatrix A).IsHermitian) : A.IsSymm := by
  have hh : (realMatrix A).IsSymm := iris_transpose hA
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
    exact iris_positive (cutShape_pos _ hn' _ hH _ (realVector_ne_zero a ha))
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
    exact iris_positive (cutShape_pos _ hn' _ hH _ (realVector_ne_zero a ha))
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


namespace OAI

namespace MetricKMedianRecovery.Ellipsoid

section
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma form_le_trans (A B C : Matrix V V ℝ) (hAB : (B-A).PosSemidef) (hBC : (C-B).PosSemidef) :
    (C-A).PosSemidef := by
  have hh := hAB.add hBC
  have he : B-A+(C-B)=C-A := by abel
  rwa [he] at hh

omit [DecidableEq V] in
lemma form_le_smul (A B : Matrix V V ℝ) (h : (B-A).PosSemidef) (r : ℝ) (hr : 0≤r) :
    (r • B-r • A).PosSemidef := by
  simpa only [smul_sub] using iris_semi h hr

omit [DecidableEq V] in
lemma form_scalar_mono (H : Matrix V V ℝ) (hH : H.PosSemidef) (r s : ℝ) (hrs : r ≤ s) :
    (s • H-r • H).PosSemidef := by
  simpa only [sub_smul] using iris_semi hH (sub_nonneg.mpr hrs)

lemma cutShape_lower (d : ℝ) (hd : 2≤d) (H : Matrix V V ℝ) (hH : H.PosDef)
    (a : V → ℝ) (ha : a≠0) : (cutShape d H a-(1/3:ℝ) • H).PosSemidef := by
  have hu := (dual_normal_properties H hH a ha).2.1
  have hc := cutMatrix_pos d (by linarith) H⁻¹ hH.inv (normalizedDual H a)
  have hs := (cutMatrix_spectral d hd H⁻¹ hH.inv (normalizedDual H a) hu).2
  have hh := inverse_antitone _ _ hc (iris_positive hH.inv (by norm_num : (0:ℝ)<3)) hs
  rw [inv_smul_real _ hH.inv _ (by norm_num : (3:ℝ)≠0),
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    ←cutShape_inverse d (by linarith) H hH a ha] at hh
  simpa only [one_div] using hh

lemma inflatedShape_lower (H : Matrix V V ℚ) (a : V → ℚ) (hn : 2≤Fintype.card V)
    (hH : (realMatrix H).PosDef) (ha : a≠0) :
    (realMatrix (rationalInflatedShape H a)-(1/3:ℝ) • realMatrix H).PosSemidef := by
  have hn' : 2≤(Fintype.card V:ℝ) := by exact_mod_cast hn
  have hc := cutShape_pos _ (by linarith : 1<(Fintype.card V:ℝ)) _ hH _ (realVector_ne_zero a ha)
  have hl := inflation_bounds (Fintype.card V) (by linarith)
  have hl0 := inflation_pos (Fintype.card V) (by omega)
  have hrs : (1:ℝ)≤1/(1-1/(8*(Fintype.card V:ℝ)^2)) := (le_div_iff₀ hl0).mpr (by linarith [hl.2])
  have hh := form_scalar_mono _ hc.posSemidef 1 _ hrs
  rw [one_smul] at hh
  rw [real_inflatedShape]
  exact form_le_trans _ _ _ (cutShape_lower _ hn' _ hH _ (realVector_ne_zero a ha)) hh

lemma stepShape_lower (D : ℕ) (hD : 0<D) (H : Matrix V V ℚ) (a : V → ℚ)
    (hn : 2≤Fintype.card V) (hH : (realMatrix H).PosDef) (ha : a≠0) :
    (realMatrix (rationalStepShape D H a)-(1/3:ℝ) • realMatrix H).PosSemidef := by
  have hn' : 1<(Fintype.card V:ℝ) := by exact_mod_cast (show 1<Fintype.card V by omega)
  have hp : (realMatrix (rationalInflatedShape H a)).PosDef := by
    rw [real_inflatedShape]
    exact iris_positive (cutShape_pos _ hn' _ hH _ (realVector_ne_zero a ha))
      (one_div_pos.mpr (inflation_pos _ (by omega)))
  have hsym := realMatrix_symm _ (gridMatrix_symm D _ (rational_symm_of_real _ hp.isHermitian))
  have hh := upperRound_above _ _ hp.isHermitian hsym _ (by positivity)
    (gridMatrix_error D hD (rationalInflatedShape H a))
  rw [←real_gridShape] at hh
  exact form_le_trans _ _ _ (inflatedShape_lower H a hn hH ha) hh

lemma stepShape_pos (D : ℕ) (hD : 0<D) (H : Matrix V V ℚ) (a : V → ℚ)
    (hn : 2≤Fintype.card V) (hH : (realMatrix H).PosDef) (ha : a≠0) :
    (realMatrix (rationalStepShape D H a)).PosDef := by
  have hh := (iris_positive hH (by norm_num : (0:ℝ)<1/3)).add_posSemidef
    (stepShape_lower D hD H a hn hH ha)
  have he : (1/3:ℝ) • realMatrix H+(realMatrix (rationalStepShape D H a)-(1/3:ℝ) • realMatrix H)=realMatrix (rationalStepShape D H a) := by abel
  rwa [he] at hh

lemma stepShape_upper (D : ℕ) (hD : 0<D) (H : Matrix V V ℚ) (a : V → ℚ)
    (hn : 2≤Fintype.card V) (hH : (realMatrix H).PosDef) (ha : a≠0) (m : ℝ)
    (hm : (realMatrix (rationalInflatedShape H a)-m • (1:Matrix V V ℝ)).PosSemidef)
    (hprecision : 2*(Fintype.card V:ℝ)/(D:ℝ)≤(1/(8*(Fintype.card V:ℝ)^2))*m) :
    ((2:ℝ) • realMatrix H-realMatrix (rationalStepShape D H a)).PosSemidef := by
  have hn' : 2≤(Fintype.card V:ℝ) := by exact_mod_cast hn
  obtain ⟨hp,hhi,hlo⟩ := stepShape_pos_bounds D hD H a hn hH ha m hm hprecision
  rw [real_inflatedShape,inflatedShape_inverse _ (by linarith) _ hH _ (realVector_ne_zero a ha)] at hhi hlo
  have hs := (robust_spectral _ hn' _ _ hH.inv _
    (dual_normal_properties _ hH _ (realVector_ne_zero a ha)).2.1 hlo hhi).1
  have hh := inverse_antitone _ _ (iris_positive hH.inv (by norm_num : (0:ℝ)<1/2)) hp.inv hs
  rw [inv_smul_real _ hH.inv _ (by norm_num : (1/2:ℝ)≠0),
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')] at hh
  norm_num at hh ⊢
  exact hh

end

open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

def gridDenominator (n T : ℕ) : ℕ := 16*n^3*3^(T+1)

lemma gridDenominator_pos (n T : ℕ) (hn : 0<n) : 0<gridDenominator n T := by
  unfold gridDenominator
  positivity

lemma gridDenominator_precision (n T : ℕ) (hn : 0<n) :
    2*(n:ℝ)/(gridDenominator n T:ℝ)=1/(8*(n:ℝ)^2)*(1/3:ℝ)^(T+1) := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp only [gridDenominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,_root_.one_div_pow]
  field_simp
  ring

lemma iterate_lower (H : ℕ → Matrix V V ℝ) (h0 : (H 0-1).PosSemidef)
    (hh : ∀ t, (H (t+1)-(1/3:ℝ) • H t).PosSemidef) :
    ∀ t, (H t-(1/3:ℝ)^t • (1:Matrix V V ℝ)).PosSemidef := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have hs := form_le_smul _ _ ih (1/3) (by norm_num)
    rw [smul_smul,←pow_succ'] at hs
    exact form_le_trans _ _ _ hs (hh t)

lemma inflatedShape_precision (H : Matrix V V ℚ) (a : V → ℚ) (hn : 2≤Fintype.card V)
    (hH : (realMatrix H).PosDef) (ha : a≠0) (t T : ℕ) (ht : t≤T)
    (hlo : (realMatrix H-(1/3:ℝ)^t • (1:Matrix V V ℝ)).PosSemidef) :
    (realMatrix (rationalInflatedShape H a)-(1/3:ℝ)^(T+1) • (1:Matrix V V ℝ)).PosSemidef := by
  have hs := form_le_smul _ _ hlo (1/3) (by norm_num)
  rw [smul_smul,←pow_succ'] at hs
  have ht' : (1/3:ℝ)^(T+1)≤(1/3:ℝ)^(t+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hm := form_scalar_mono (1:Matrix V V ℝ) Matrix.PosSemidef.one _ _ ht'
  exact form_le_trans _ _ _ hm (form_le_trans _ _ _ hs (inflatedShape_lower H a hn hH ha))

lemma gridDenominator_size (n T : ℕ) : gridDenominator n T≤2^(4+3*n+2*(T+1)) := by
  have hn : n≤2^n := (Nat.lt_two_pow_self).le
  have ht : 3^(T+1)≤(2^2)^(T+1) := Nat.pow_le_pow_left (by norm_num) _
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hn 3)) ht
  have he : 16*(2^n)^3*(2^2)^(T+1)=2^(4+3*n+2*(T+1)) := by
    calc
      _ = 2^4*(2^n)^3*(2^2)^(T+1) := rfl
      _ = _ := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]; congr 1; ring
  exact hh.trans_eq he

end MetricKMedianRecovery.Ellipsoid

end OAI


namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility
open scoped Matrix

structure State (n : ℕ) where
  shape : Matrix (Fin n) (Fin n) ℚ
  center : Fin n → ℚ

def badRow {n : ℕ} (rows : List (Row n)) (c : Fin n → ℚ) : Option (Row n) :=
  rows.find? (fun r => decide (r.bound<r.value c))

def advance {n : ℕ} (D : ℕ) (rows : List (Row n)) (S : State n) : State n :=
  match badRow rows S.center with
  | none => S
  | some r => if r.coeff=0 then S else
      ⟨rationalStepShape D S.shape r.coeff,rationalStepCenter S.shape r.coeff S.center⟩

def iterate {n : ℕ} (D : ℕ) (rows : List (Row n)) (S : State n) : ℕ → State n
  | 0 => S
  | t+1 => advance D rows (iterate D rows S t)

lemma badRow_none {n : ℕ} (rows : List (Row n)) (c : Fin n → ℚ) :
    badRow rows c=none ↔ ∀ r∈rows, r.Holds c := by
  simp only [badRow,List.find?_eq_none,decide_eq_true_eq,not_lt,Row.Holds]

lemma badRow_some {n : ℕ} (rows : List (Row n)) (c : Fin n → ℚ) (r : Row n)
    (hr : badRow rows c=some r) : r∈rows ∧ r.bound<r.value c := by
  have hb := List.find?_some (p:=fun q : Row n => decide (q.bound<q.value c)) hr
  exact ⟨List.mem_of_find?_eq_some hr,of_decide_eq_true hb⟩

lemma advance_eq_self {n : ℕ} (D : ℕ) (rows : List (Row n)) (S : State n)
    (h : ∀ r∈rows, r.Holds S.center) : advance D rows S=S := by
  simp only [advance,(badRow_none rows S.center).mpr h]

lemma iterate_stable {n : ℕ} (D : ℕ) (rows : List (Row n)) (S : State n)
    (t k : ℕ) (ht : ∀ r∈rows, r.Holds (iterate D rows S t).center) :
    iterate D rows S (t+k)=iterate D rows S t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,iterate,ih,advance_eq_self D rows _ ht]

lemma badRow_nonzero {n : ℕ} (rows : List (Row n)) (c : Fin n → ℚ) (r : Row n)
    (hr : badRow rows c=some r) (x : Fin n → ℝ) (hx : ∀ q∈rows, q.RealHolds x) :
    r.coeff≠0 := by
  intro he
  obtain ⟨hmem,hbad⟩ := badRow_some rows c r hr
  have hh := hx r hmem
  simp only [Row.RealHolds,Row.realValue,he,Pi.zero_apply,Rat.cast_zero,zero_mul,
    Finset.sum_const_zero] at hh
  have hhq : (0:ℚ)≤r.bound := (Rat.cast_nonneg (K:=ℝ)).mp hh
  simp only [Row.value,he,Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hbad
  exact (not_lt_of_ge hhq) hbad

lemma advance_pos_lower {n : ℕ} (D : ℕ) (hD : 0<D) (rows : List (Row n)) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef) :
    (realMatrix (advance D rows S).shape).PosDef ∧
    (realMatrix (advance D rows S).shape-(1/3:ℝ) • realMatrix S.shape).PosSemidef := by
  unfold advance
  split
  · exact ⟨hS,by simpa only [one_smul] using form_scalar_mono _ hS.posSemidef (1/3) 1 (by norm_num)⟩
  · split_ifs with ha
    · exact ⟨hS,by simpa only [one_smul] using form_scalar_mono _ hS.posSemidef (1/3) 1 (by norm_num)⟩
    · exact ⟨stepShape_pos D hD _ _ (by simpa using hn) hS ha,
        stepShape_lower D hD _ _ (by simpa using hn) hS ha⟩

lemma iterate_pos {n : ℕ} (D : ℕ) (hD : 0<D) (rows : List (Row n)) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef) (t : ℕ) :
    (realMatrix (iterate D rows S t).shape).PosDef := by
  induction t with
  | zero => exact hS
  | succ t ih => exact (advance_pos_lower D hD rows _ hn ih).1

lemma iterate_shape_lower {n : ℕ} (D : ℕ) (hD : 0<D) (rows : List (Row n)) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef) (h0 : (realMatrix S.shape-1).PosSemidef) (t : ℕ) :
    (realMatrix (iterate D rows S t).shape-(1/3:ℝ)^t • (1:Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  apply iterate_lower (fun t => realMatrix (iterate D rows S t).shape) h0 _ t
  intro k
  exact (advance_pos_lower D hD rows _ hn (iterate_pos D hD rows S hn hS k)).2

lemma advance_contains {n : ℕ} (D : ℕ) (hD : 0<D) (rows : List (Row n)) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef) (x : Fin n → ℝ)
    (hx : ∀ q∈rows, q.RealHolds x)
    (hball : quad (realMatrix S.shape)⁻¹ (x-realVector S.center)≤1) :
    quad (realMatrix (advance D rows S).shape)⁻¹ (x-realVector (advance D rows S).center)≤1 := by
  unfold advance
  split
  · exact hball
  next r hr =>
    have ha := badRow_nonzero rows S.center r hr x hx
    rw [if_neg ha]
    apply rational_step_contains D hD S.shape r.coeff S.center (by simpa using hn) hS ha x hball
    obtain ⟨hmem,hbad⟩ := badRow_some rows S.center r hr
    have hh := hx r hmem
    have hh' : (r.bound:ℝ)<(r.value S.center:ℝ) := Rat.cast_lt.mpr hbad
    have he : realVector r.coeff ⬝ᵥ (x-realVector S.center)=r.realValue x-(r.value S.center:ℝ) := by
      simp only [realVector,dotProduct,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
        Row.realValue,Row.value,Rat.cast_sum,Rat.cast_mul]
    rw [he]
    exact sub_nonpos.mpr (hh.trans hh'.le)

lemma iterate_contains {n : ℕ} (D : ℕ) (hD : 0<D) (rows : List (Row n)) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef) (x : Fin n → ℝ)
    (hx : ∀ q∈rows, q.RealHolds x)
    (hball : quad (realMatrix S.shape)⁻¹ (x-realVector S.center)≤1) (t : ℕ) :
    quad (realMatrix (iterate D rows S t).shape)⁻¹ (x-realVector (iterate D rows S t).center)≤1 := by
  induction t with
  | zero => exact hball
  | succ t ih => exact advance_contains D hD rows _ hn (iterate_pos D hD rows S hn hS t) x hx ih

end MetricKMedianRecovery.Ellipsoid

end OAI


namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility
open scoped Matrix

lemma growth_up_to (f : ℕ → ℝ) (g : ℝ) (hg : 0≤g) (T : ℕ)
    (hf : ∀ t<T, g*f t≤f (t+1)) : g^T*f 0≤f T := by
  have h (k : ℕ) (hk : k≤T) : g^k*f 0≤f k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = g*(g^k*f 0) := by rw [pow_succ]; ring
        _ ≤ g*f k := mul_le_mul_of_nonneg_left (ih (by omega)) hg
        _ ≤ _ := hf k (by omega)
  exact h T le_rfl

lemma iterate_invalid_before {n : ℕ} (D : ℕ) (rows : List (Row n)) (S : State n)
    (T t : ℕ) (ht : t≤T)
    (hT : ¬∀ r∈rows, r.Holds (iterate D rows S T).center) :
    ¬∀ r∈rows, r.Holds (iterate D rows S t).center := by
  intro hh
  have he := iterate_stable D rows S t (T-t) hh
  rw [Nat.add_sub_of_le ht] at he
  exact hT (he.symm ▸ hh)

lemma iterate_determinant_growth {n : ℕ} (rows : List (Row n)) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef) (h0 : (realMatrix S.shape-1).PosSemidef)
    (T : ℕ) (hT : ¬∀ r∈rows, r.Holds (iterate (gridDenominator n T) rows S T).center)
    (x : Fin n → ℝ) (hx : ∀ r∈rows, r.RealHolds x) :
    (1+1/(2*(n:ℝ)))^T*(realMatrix S.shape)⁻¹.det≤
      (realMatrix (iterate (gridDenominator n T) rows S T).shape)⁻¹.det := by
  let D := gridDenominator n T
  have hD := gridDenominator_pos n T (by omega)
  have hg : 0≤1+1/(2*(n:ℝ)) := by positivity
  apply growth_up_to (fun t => (realMatrix (iterate D rows S t).shape)⁻¹.det) _ hg T
  intro t ht
  let St := iterate D rows S t
  have hbad : ¬∀ r∈rows, r.Holds St.center := iterate_invalid_before D rows S T t ht.le hT
  have hrow : ∃ r, badRow rows St.center=some r := by
    cases he : badRow rows St.center with
    | none => exact (hbad ((badRow_none rows St.center).mp he)).elim
    | some r => exact ⟨r,rfl⟩
  obtain ⟨r,hr⟩ := hrow
  have ha := badRow_nonzero rows St.center r hr x hx
  have hp := iterate_pos D hD rows S hn hS t
  have hlo := iterate_shape_lower D hD rows S hn hS h0 t
  have hpre := inflatedShape_precision St.shape r.coeff (by simpa using hn) hp ha t T ht.le hlo
  have hpr : 2*(Fintype.card (Fin n):ℝ)/(D:ℝ)≤
      (1/(8*(Fintype.card (Fin n):ℝ)^2))*(1/3:ℝ)^(T+1) := by
    simpa only [Fintype.card_fin,D] using (gridDenominator_precision n T (by omega)).le
  have hh := rational_step_growth D hD St.shape r.coeff (by simpa using hn) hp ha
    ((1/3:ℝ)^(T+1)) hpre hpr
  change (1+1/(2*(n:ℝ)))*(realMatrix St.shape)⁻¹.det≤
    (realMatrix (advance D rows St).shape)⁻¹.det
  simpa only [advance,hr,if_neg ha,Fintype.card_fin] using hh

lemma iterate_block_growth {n : ℕ} (rows : List (Row n)) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef) (h0 : (realMatrix S.shape-1).PosSemidef)
    (L : ℕ) (hT : ¬∀ r∈rows, r.Holds (iterate (gridDenominator n (2*n*L)) rows S (2*n*L)).center)
    (x : Fin n → ℝ) (hx : ∀ r∈rows, r.RealHolds x) :
    (2:ℝ)^L*(realMatrix S.shape)⁻¹.det≤
      (realMatrix (iterate (gridDenominator n (2*n*L)) rows S (2*n*L)).shape)⁻¹.det := by
  have hh := iterate_determinant_growth rows S hn hS h0 (2*n*L) hT x hx
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (robust_block_growth n (by omega)) L
  rw [←pow_mul] at hb
  exact (mul_le_mul_of_nonneg_right hb hS.inv.det_pos.le).trans hh

lemma factorial_bit_bound (n : ℕ) : (n.factorial:ℝ)≤(2:ℝ)^(n*n) := by
  have h : n.factorial≤2^(n*n) := by
    calc
      _ ≤ n^n := Nat.factorial_le_pow n
      _ ≤ (2^n)^n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := by rw [pow_mul]
  exact_mod_cast h

def iterationBlocks (n p s : ℕ) : ℕ := n*n+2*n*(p+s)+1

def iterationBudget (n p s : ℕ) : ℕ := 2*n*iterationBlocks n p s

lemma determinant_budget (n p s : ℕ) (R r : ℝ) (hR : 0<R) (hr : 0<r)
    (hRp : R≤(2:ℝ)^s) (hrp : 1/r≤(2:ℝ)^p) :
    (n.factorial:ℝ)*(1/r^2)^n < (2:ℝ)^(iterationBlocks n p s)*(1/R^2)^n := by
  have hratio : R/r≤(2:ℝ)^(p+s) := by
    calc
      _ = (1/r)*R := by ring
      _ ≤ (2:ℝ)^p*2^s := mul_le_mul hrp hRp hR.le (by positivity)
      _ = _ := (pow_add _ _ _).symm
  have hp := pow_le_pow_left₀ (div_nonneg hR.le hr.le) hratio (2*n)
  have hall := mul_le_mul (factorial_bit_bound n) hp (by positivity) (by positivity)
  have he : (2:ℝ)^(n*n)*((2:ℝ)^(p+s))^(2*n)=(2:ℝ)^(n*n+2*n*(p+s)) := by
    rw [←pow_mul,←pow_add]
    congr 1
    ring
  rw [he] at hall
  have hlt : (2:ℝ)^(n*n+2*n*(p+s))<(2:ℝ)^(iterationBlocks n p s) := by
    apply pow_lt_pow_right₀ (by norm_num)
    exact Nat.lt_succ_self _
  have hbound := hall.trans_lt hlt
  have heq : (n.factorial:ℝ)*(1/r^2)^n=
      ((n.factorial:ℝ)*(R/r)^(2*n))*(1/R^2)^n := by
    simp only [pow_mul,div_pow,one_pow]
    field_simp; ring
  rw [heq]
  exact mul_lt_mul_of_pos_right hbound (by positivity)

end MetricKMedianRecovery.Ellipsoid

end OAI

#print axioms OAI.MetricKMedianRecovery.Ellipsoid.inflation_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.robust_scalar_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.robust_cut_det
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.robust_block_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_le_of_sub
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_cauchy_unit
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutMatrix_spectral
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.inflation_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.robust_spectral
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutShape_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.centerUpdate
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.shape_center_contains
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.inflatedShape_inverse
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.upperRound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.upperRound_above
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.upperRound_relative
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.upperRound_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.upperRound_inverse_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridShape
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.real_gridShape
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rational_symm_of_real
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.real_smul_matrix
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalInflatedShape
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalStepShape
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalStepCenter
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.real_inflatedShape
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.real_stepCenter
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.realVector_ne_zero
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.stepShape_pos_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rational_step_contains
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rational_step_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.form_le_trans
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.form_le_smul
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.form_scalar_mono
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutShape_lower
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.inflatedShape_lower
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.stepShape_lower
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.stepShape_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.stepShape_upper
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridDenominator
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridDenominator_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridDenominator_precision
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_lower
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.inflatedShape_precision
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridDenominator_size
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.State
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.badRow
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.advance
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.badRow_none
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.badRow_some
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.advance_eq_self
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_stable
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.badRow_nonzero
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.advance_pos_lower
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_shape_lower
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.advance_contains
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_contains
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.growth_up_to
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_invalid_before
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_determinant_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_block_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.factorial_bit_bound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterationBlocks
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterationBudget
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.determinant_budget
