import Polylog.BeamRound

/- Modified for this Lean 4.37 project from OpenAI's Lean math library
at 231fff3d84657fd4e36282e32c099d048bbe6b68, KMedianRecovery,
under Apache 2.0. See LICENSE-Box and REFERENCE.md. Imports narrowed,
source sections selected and combined. The exact feasibility argument
uses this project's rational minimum bound. -/

-- Source Recovery/FormTrans.lean
namespace OAI

namespace MetricKMedianRecovery.Ellipsoid

section
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma form_le_trans (A B C : Matrix V V ℝ) (hAB : (B-A).PosSemidef) (hBC : (C-B).PosSemidef) :
    (C-A).PosSemidef := by
  have hh := hAB.add hBC
  have he : B-A+(C-B)=C-A := by abel
  rwa [he] at hh

omit [Fintype V] [DecidableEq V] in
lemma form_le_smul (A B : Matrix V V ℝ) (h : (B-A).PosSemidef) (r : ℝ) (hr : 0≤r) :
    (r • B-r • A).PosSemidef := by
  simpa only [smul_sub] using h.smul hr

omit [Fintype V] [DecidableEq V] in
lemma form_scalar_mono (H : Matrix V V ℝ) (hH : H.PosSemidef) (r s : ℝ) (hrs : r ≤ s) :
    (s • H-r • H).PosSemidef := by
  simpa only [sub_smul] using hH.smul (sub_nonneg.mpr hrs)

lemma cutShape_lower (d : ℝ) (hd : 2≤d) (H : Matrix V V ℝ) (hH : H.PosDef)
    (a : V → ℝ) (ha : a≠0) : (cutShape d H a-(1/3:ℝ) • H).PosSemidef := by
  have hu := (dual_normal_properties H hH a ha).2.1
  have hc := cutMatrix_pos d (by linarith) H⁻¹ hH.inv (normalizedDual H a)
  have hs := (cutMatrix_spectral d hd H⁻¹ hH.inv (normalizedDual H a) hu).2
  have hh := inverse_antitone _ _ hc (hH.inv.smul (by norm_num : (0:ℝ)<3)) hs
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
    exact (cutShape_pos _ hn' _ hH _ (realVector_ne_zero a ha)).smul
      (one_div_pos.mpr (inflation_pos _ (by omega)))
  have hsym := realMatrix_symm _ (gridMatrix_symm D _ (rational_symm_of_real _ hp.isHermitian))
  have hh := upperRound_above _ _ hp.isHermitian hsym _ (by positivity)
    (gridMatrix_error D hD (rationalInflatedShape H a))
  rw [←real_gridShape] at hh
  exact form_le_trans _ _ _ (inflatedShape_lower H a hn hH ha) hh

lemma stepShape_pos (D : ℕ) (hD : 0<D) (H : Matrix V V ℚ) (a : V → ℚ)
    (hn : 2≤Fintype.card V) (hH : (realMatrix H).PosDef) (ha : a≠0) :
    (realMatrix (rationalStepShape D H a)).PosDef := by
  have hh := (hH.smul (by norm_num : (0:ℝ)<1/3)).add_posSemidef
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
  have hh := inverse_antitone _ _ (hH.inv.smul (by norm_num : (0:ℝ)<1/2)) hp.inv hs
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

omit [Fintype V] in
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

-- Source Recovery/State.lean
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
    rw [ite_eq_right ha]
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

-- Source Recovery/IterationBlocks.lean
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
  simpa only [advance,hr,ite_eq_right ha,Fintype.card_fin] using hh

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
    field_simp
  rw [heq]
  exact mul_lt_mul_of_pos_right hbound (by positivity)

end MetricKMedianRecovery.Ellipsoid

end OAI
