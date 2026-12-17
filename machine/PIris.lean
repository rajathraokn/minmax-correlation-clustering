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
import PPrism
import CorrelationClustering.AstraBoxIris
open CorrelationClustering.Astra.UnitBox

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

lemma unit_ball_cut {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℝ) (hd : 1<d) (u x : E) (hu : ‖u‖=1) (hx : ‖x‖≤1) (hcut : ⟪u,x⟫_ℝ≤0) :
    (d^2-1)/d^2*‖x+(1/(d+1)) • u‖^2+
      (2*(d+1)/d^2)*⟪u,x+(1/(d+1)) • u⟫_ℝ^2 ≤ 1 := by
  have ht1 : -1≤⟪u,x⟫_ℝ := by
    have hh := abs_real_inner_le_norm u x
    rw [hu,one_mul] at hh
    exact (abs_le.mp (hh.trans hx)).1
  have hs : ‖x‖^2≤1 := by nlinarith [norm_nonneg x]
  have hnorm : ‖x+(1/(d+1)) • u‖^2 =
      ‖x‖^2+2*⟪u,x⟫_ℝ/(d+1)+(1/(d+1))^2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,inner_smul_right,
      real_inner_comm x u]
    ring
  have hinner : ⟪u,x+(1/(d+1)) • u⟫_ℝ = ⟪u,x⟫_ℝ+1/(d+1) := by
    simp [inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,hu]
  rw [hnorm,hinner]
  exact scalar_cut_bound d _ _ hd hs hcut ht1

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
    _ = (1-1/(n:ℝ))*(((n:ℝ)+1)/((n:ℝ)-1)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (div_nonneg (by positivity) (by linarith))

end MetricKMedianRecovery.Ellipsoid

end OAI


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
  exact iris_cut hM (M *ᵥ u) hα hβ

omit [DecidableEq V] in
lemma quad_cutMatrix (d : ℝ) (M : Matrix V V ℝ) (u x : V → ℝ) :
    quad (cutMatrix d M u) x = (d^2-1)/d^2*quad M x+
      (2*(d+1)/d^2)*(x ⬝ᵥ (M *ᵥ u))^2 := by
  simp only [quad,cutMatrix,add_mulVec,smul_mulVec_assoc,dotProduct_add,
    dotProduct_smul,iris_action,smul_eq_mul]
  rw [dotProduct_comm (M *ᵥ u) x]
  ring

omit [DecidableEq V] in
lemma bilinear_symm (M : Matrix V V ℝ) (hM : M.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  have ht : Mᵀ=M := iris_transpose hM
  rw [dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]

omit [DecidableEq V] in
lemma quad_add_scaled (M : Matrix V V ℝ) (hM : M.IsHermitian) (x u : V → ℝ) (t : ℝ) :
    quad M (x+t • u)=quad M x+2*t*(u ⬝ᵥ (M *ᵥ x))+t^2*quad M u := by
  simp only [quad,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  rw [bilinear_symm M hM x u]
  ring

omit [DecidableEq V] in
lemma quad_nonneg (M : Matrix V V ℝ) (hM : M.PosSemidef) (x : V → ℝ) : 0≤quad M x := by
  simpa only [star_trivial,quad] using hM.2 x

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
  exact iris_det M hM u hu γ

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
  simp only [quad,smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]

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
      have hi : δ*d=1/(32*d) := by dsimp [δ]; field_simp; ring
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
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma det_ge_one (M : Matrix V V ℝ) (hM : M.IsHermitian)
    (hbound : (M-1).PosSemidef) : 1≤M.det := by
  have he (i : V) : 1≤hM.eigenvalues i := by
    let v := hM.eigenvectorBasis i
    have hv : star (v : V → ℝ) ⬝ᵥ (v : V → ℝ)=1 := by
      rw [dotProduct_comm]
      change @inner ℝ _ _ v v = 1
      rw [real_inner_self_eq_norm_sq]
      simp only [v,hM.eigenvectorBasis.orthonormal.1 i,one_pow,algebraMap.coe_one]
    have hp := hbound.2 (v : V → ℝ)
    simp only [sub_mulVec,one_mulVec,dotProduct_sub,hv] at hp
    have hval := hM.eigenvalues_eq i
    change hM.eigenvalues i = star (v : V → ℝ) ⬝ᵥ (M *ᵥ (v : V → ℝ)) at hval
    linarith
  rw [hM.det_eq_prod_eigenvalues]
  apply le_trans (b := ∏ _i : V, (1:ℝ)) (by simp)
  exact Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ => by simpa using he i

lemma det_mono_posDef (A B : Matrix V V ℝ) (hA : A.PosDef)
    (hBA : (B-A).PosSemidef) : A.det≤B.det := by
  let S : Matrix V V ℝ := hA.posSemidef.sqrt
  have hS : S.PosSemidef := hA.posSemidef.posSemidef_sqrt
  have hsq : S*S=A := hA.posSemidef.sqrt_mul_self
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
    simpa only [Ring.inverse_eq_inv] using inv_ne_zero hSd
  have hp : 0<K.det^2 := sq_pos_of_ne_zero hK0
  have hh : K.det^2*A.det≤K.det^2*B.det := by nlinarith [hd]
  exact le_of_mul_le_mul_left hh hp

end MetricKMedianRecovery.Ellipsoid

end OAI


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
  exact ⟨hM,by simpa only [star_trivial,quad] using h⟩

def lowerRound (Q : Matrix V V ℝ) (e : ℝ) : Matrix V V ℝ :=
  Q-((Fintype.card V:ℝ)*e) • (1 : Matrix V V ℝ)

lemma lowerRound_bounds (A Q : Matrix V V ℝ) (hA : A.IsHermitian) (hQ : Q.IsHermitian)
    (e : ℝ) (he : 0≤e) (hentry : ∀ i j, |Q i j-A i j|≤e) :
    (A-lowerRound Q e).PosSemidef ∧
    (lowerRound Q e-(A-((2*(Fintype.card V:ℝ)*e) • (1 : Matrix V V ℝ)))).PosSemidef := by
  have hL : (lowerRound Q e).IsHermitian := hQ.sub (iris_herm isHermitian_one _)
  have hlow : (A-(2*(Fintype.card V:ℝ)*e) • (1:Matrix V V ℝ)).IsHermitian :=
    hA.sub (iris_herm isHermitian_one _)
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
  apply posSemidef_of_quad _ ((hQ.sub (iris_herm isHermitian_one _)).sub (iris_herm hA _))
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
  have hh := (iris_positive hA (show 0<1-ε by linarith)).add_posSemidef hrel
  have heq : (1-ε) • A+(lowerRound Q e-(1-ε) • A)=lowerRound Q e := by abel
  rwa [heq] at hh

lemma lowerRound_det (A Q : Matrix V V ℝ) (hA : A.PosDef) (hQ : Q.IsHermitian)
    (e m ε : ℝ) (he : 0≤e) (hε : 0≤ε) (hε1 : ε<1)
    (hentry : ∀ i j, |Q i j-A i j|≤e)
    (hm : (A-m • (1:Matrix V V ℝ)).PosSemidef)
    (hprecision : 2*(Fintype.card V:ℝ)*e≤ε*m) :
    (1-ε)^(Fintype.card V)*A.det≤(lowerRound Q e).det := by
  have hh := det_mono_posDef ((1-ε) • A) (lowerRound Q e)
    (iris_positive hA (show 0<1-ε by linarith))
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


namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma hermitian_vecMul (H : Matrix V V ℝ) (hH : H.IsHermitian) (a : V → ℝ) :
    a ᵥ* H=H *ᵥ a := by
  have ht : Hᵀ=H := iris_transpose hH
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
    iris_mul,hv,iris_post,hermitian_vecMul H hH.isHermitian a,
    iris_cross,iris_right,smul_smul]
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
    simpa only [quad,star_trivial] using hH.2 _ ha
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
    rw [hv,iris_left,iris_right,smul_smul,smul_smul,smul_add,smul_smul]
    congr 1
    congr 1
    have hs2 := Real.sq_sqrt hq.le
    field_simp
    linear_combination -2*d^2*(d^2-1)*hs2
  have hc : 1+2/((d-1)*quad H a)*quad H a≠0 := by
    have hh : 1+2/((d-1)*quad H a)*quad H a=(d+1)/(d-1) := by field_simp; ring
    rw [hh]
    exact div_ne_zero hdp hdm
  have hinner : (H⁻¹+(2/((d-1)*quad H a)) • vecMulVec a a).PosDef := by
    have hp := cutMatrix_pos d hd H⁻¹ hH.inv (normalizedDual H a)
    rw [he] at hp
    have hscale : (0:ℝ)<d^2/(d^2-1) := div_pos (by positivity) (by nlinarith)
    have hh := iris_positive hp hscale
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
    have he : (q-1/(D:ℚ))*(D:ℚ)=(D:ℚ)*q-1 := by field_simp; ring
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
  unfold IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]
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
    field_simp; ring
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
    have hs : ((q:ℝ)*w)^2=(p:ℝ)*(q:ℝ) := by rw [mul_pow,hw2]; field_simp; ring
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
      field_simp; ring
    rw [hh]
    linarith

end MetricKMedianRecovery.Ellipsoid

end OAI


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

lemma quad_single (M : Matrix V V ℝ) (i : V) : quad M ((Pi.single i 1 : V → ℝ))=M i i := by
  simp [quad]

lemma entry_bound_of_diagonal (M : Matrix V V ℝ) (hM : M.PosSemidef) (K : ℝ)
    (hdiag : ∀ i, M i i≤K) : ∀ i j, |M i j|≤K := by
  intro i j
  have he : ((Pi.single j 1 : V → ℝ)) ⬝ᵥ (M *ᵥ ((Pi.single i 1 : V → ℝ)))=M i j := by
    simp only [single_one_dotProduct,mulVec_single_one]
    exact congrArg (fun A => A i j) (iris_transpose hM.isHermitian)
  have hp := quad_nonneg M hM (((Pi.single i 1 : V → ℝ))+(1:ℝ) • ((Pi.single j 1 : V → ℝ)))
  have hm := quad_nonneg M hM (((Pi.single i 1 : V → ℝ))+(-1:ℝ) • ((Pi.single j 1 : V → ℝ)))
  rw [quad_add_scaled M hM.isHermitian,quad_single,quad_single,he] at hp hm
  exact abs_le.mpr ⟨by linarith [hdiag i,hdiag j],by linarith [hdiag i,hdiag j]⟩

lemma det_bound_of_diameters (M : Matrix V V ℝ) (hM : M.PosDef)
    (z : V → ℝ) (r : ℝ) (hr : 0<r)
    (hball : ∀ i, quad M (z+r • (Pi.single i 1 : V → ℝ))≤1 ∧
      quad M (z+(-r) • (Pi.single i 1 : V → ℝ))≤1) :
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

#print axioms OAI.MetricKMedianRecovery.Ellipsoid.scalar_cut_bound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.unit_ball_cut
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.determinant_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutMatrix
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutMatrix_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_cutMatrix
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.bilinear_symm
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_add_scaled
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_nonneg
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.matrix_cut_contains
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rank_one_det
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutMatrix_det
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_smul_vec
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_smul_matrix
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_perturb
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_cut_unit
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.center_inflation_scalar
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.approximate_center_contains
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.det_ge_one
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.det_mono_posDef
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.sqNorm
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_one
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_sub_matrix
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_entry_perturb
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.posSemidef_of_quad
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.lowerRound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.lowerRound_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.lowerRound_relative
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.lowerRound_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.lowerRound_det
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.posDef_mul_inverse_vec
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_inverse_vec
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.inverse_antitone
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.inv_smul_real
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.hermitian_vecMul
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rank_one_shape_inverse
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.normalizedDual
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.dual_normal_properties
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutShape
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutShape_inverse
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridFloor
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.realMatrix
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridMatrix
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridFloor_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridFloor_error
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.realMatrix_symm
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridMatrix_symm
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridMatrix_error
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridFloor_numerator_bound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.sqrtUpperFraction
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.sqrtUpperFraction_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.realVector
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalQuad
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalCutShape
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalRootUpper
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalRootUpper_bounds
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.real_mulVec
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.real_quad
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.real_cutShape
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.sqrt_ratio
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quad_single
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.entry_bound_of_diagonal
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.det_bound_of_diameters
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.cutMatrix_grows
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.block_growth
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.sequence_growth
