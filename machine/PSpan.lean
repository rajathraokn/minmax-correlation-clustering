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
import PBeam


namespace OAI

namespace MetricKMedianRecovery.RationalHeight
open scoped BigOperators

def Height (q : ℚ) (b : ℕ) : Prop := q.num.natAbs≤2^b ∧ q.den≤2^b

lemma Height.mono {q : ℚ} {b c : ℕ} (h : Height q b) (hc : b≤c) : Height q c :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by norm_num) hc),h.2.trans (Nat.pow_le_pow_right (by norm_num) hc)⟩

lemma zero (b : ℕ) : Height 0 b := by
  constructor
  · simp
  · simpa using (one_le_pow₀ (by norm_num : (1:ℕ)≤2) : 1≤2^b)

lemma of_fraction (p : ℤ) (d b : ℕ) (hd : 0<d) (hp : p.natAbs≤2^b) (hdb : d≤2^b) :
    Height ((p:ℚ)/(d:ℚ)) b := by
  constructor
  · by_cases hz : p=0
    · simp [hz]
    · have hh := Rat.num_dvd p (by exact_mod_cast hd.ne' : (d:ℤ)≠0)
      rw [←Rat.intCast_div_eq_divInt] at hh
      simp only [Int.cast_natCast] at hh
      exact (Nat.le_of_dvd (by omega : 0<p.natAbs) (Int.natAbs_dvd_natAbs.mpr hh)).trans hp
  · have hh := Rat.den_dvd p (d:ℤ)
    rw [←Rat.intCast_div_eq_divInt] at hh
    simp only [Int.cast_natCast] at hh
    exact (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp hh)).trans hdb

lemma natCast (n b : ℕ) (hn : n≤2^b) : Height (n:ℚ) b := by
  constructor
  · simpa using hn
  · simpa using (one_le_pow₀ (by norm_num : (1:ℕ)≤2) : 1≤2^b)

lemma Height.neg {q : ℚ} {b : ℕ} (hq : Height q b) : Height (-q) b := by
  simpa only [Height,Rat.num_neg_eq_neg_num,Int.natAbs_neg,Rat.den_neg_eq_den] using hq

lemma Height.add {q r : ℚ} {b c : ℕ} (hq : Height q b) (hr : Height r c) :
    Height (q+r) (b+c+1) := by
  have hn : (q.num*(r.den:ℤ)+r.num*(q.den:ℤ)).natAbs≤2^(b+c+1) := by
    calc
      _ ≤ q.num.natAbs*r.den+r.num.natAbs*q.den := by
        simpa only [Int.natAbs_mul,Int.natAbs_natCast] using
          Int.natAbs_add_le (q.num*(r.den:ℤ)) (r.num*(q.den:ℤ))
      _ ≤ 2^b*2^c+2^c*2^b := Nat.add_le_add (Nat.mul_le_mul hq.1 hr.2) (Nat.mul_le_mul hr.1 hq.2)
      _ = _ := by rw [pow_succ,pow_add]; ring
  have hd : q.den*r.den≤2^(b+c+1) := by
    have hh := Nat.mul_le_mul hq.2 hr.2
    rw [←pow_add] at hh
    exact hh.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have he : q+r=((q.num*(r.den:ℤ)+r.num*(q.den:ℤ):ℤ):ℚ)/(q.den*r.den:ℕ) := by
    nth_rw 1 [←Rat.num_div_den q]
    nth_rw 1 [←Rat.num_div_den r]
    push_cast
    convert div_add_div (q.num:ℚ) (r.num:ℚ) (by exact_mod_cast q.den_nz : (q.den:ℚ)≠0) (by exact_mod_cast r.den_nz : (r.den:ℚ)≠0) using 1
    ring
  rw [he]
  exact of_fraction _ _ _ (Nat.mul_pos q.den_pos r.den_pos) hn hd

lemma Height.sub {q r : ℚ} {b c : ℕ} (hq : Height q b) (hr : Height r c) :
    Height (q-r) (b+c+1) := by
  rw [sub_eq_add_neg]
  exact hq.add hr.neg

lemma Height.mul {q r : ℚ} {b c : ℕ} (hq : Height q b) (hr : Height r c) :
    Height (q*r) (b+c) := by
  have hn : (q.num*r.num).natAbs≤2^(b+c) := by
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul hq.1 hr.1
  have hd : q.den*r.den≤2^(b+c) := by rw [pow_add]; exact Nat.mul_le_mul hq.2 hr.2
  have he : q*r=((q.num*r.num:ℤ):ℚ)/(q.den*r.den:ℕ) := by
    nth_rw 1 [←Rat.num_div_den q]
    nth_rw 1 [←Rat.num_div_den r]
    push_cast
    exact div_mul_div_comm _ _ _ _
  rw [he]
  exact of_fraction _ _ _ (Nat.mul_pos q.den_pos r.den_pos) hn hd

lemma Height.inv {q : ℚ} {b : ℕ} (hq : Height q b) : Height q⁻¹ b := by
  by_cases hz : q=0
  · subst q
    simpa only [inv_zero] using zero b
  · have hn : q.num≠0 := Rat.num_ne_zero.mpr hz
    rw [Rat.inv_def']
    constructor
    · have h := Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd (q.den:ℤ) hn)
      rw [Int.natAbs_natCast] at h
      exact (Nat.le_of_dvd q.den_pos h).trans hq.2
    · have h := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd (q.den:ℤ) q.num)
      rw [Int.natAbs_natCast] at h
      exact (Nat.le_of_dvd (by omega : 0<q.num.natAbs) h).trans hq.1

lemma Height.div {q r : ℚ} {b c : ℕ} (hq : Height q b) (hr : Height r c) :
    Height (q/r) (b+c) := by
  rw [div_eq_mul_inv]
  exact hq.mul hr.inv

lemma Height.pow {q : ℚ} {b : ℕ} (hq : Height q b) (k : ℕ) : Height (q^k) (k*b) := by
  induction k with
  | zero => simpa using natCast 1 0 (by norm_num)
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hq

lemma sum {V : Type*} [Fintype V] (f : V → ℚ) (b : ℕ) (hf : ∀ i,Height (f i) b) :
    Height (∑ i,f i) (Fintype.card V*(b+1)) := by
  have haux (s : Finset V) : Height (∑ i∈s,f i) (s.card*(b+1)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using zero 0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
      convert (hf a).add ih using 1
      ring
  simpa using haux Finset.univ

lemma sqrtFraction (p d D b e : ℕ) (hp : p≤2^b) (hd : d≤2^b) (hD : D≤2^e)
    (hd0 : 0<d) (hD0 : 0<D) :
    Height (((Nat.sqrt (p*d*D^2)+1:ℕ):ℚ)/(d*D:ℕ)) (2*b+2*e+1) := by
  have harg : p*d*D^2≤2^(2*b+2*e) := by
    calc
      _ ≤ 2^b*2^b*(2^e)^2 := Nat.mul_le_mul (Nat.mul_le_mul hp hd) (Nat.pow_le_pow_left hD 2)
      _ = _ := by rw [←pow_add,←pow_mul,←pow_add]; congr 1; omega
  have hs : Nat.sqrt (p*d*D^2)+1≤2^(2*b+2*e+1) := by
    have hh := (Nat.sqrt_le_self (p*d*D^2)).trans harg
    have ho : 1≤2^(2*b+2*e) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 2^(2*b+2*e)+1 := Nat.add_le_add_right hh 1
      _ ≤ 2^(2*b+2*e)*2 := by omega
      _ = _ := (Nat.pow_succ 2 (2*b+2*e)).symm
  have hden : d*D≤2^(2*b+2*e+1) := by
    have hh := Nat.mul_le_mul hd hD
    rw [←pow_add] at hh
    exact hh.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  simpa only [Int.cast_natCast] using of_fraction ((Nat.sqrt (p*d*D^2)+1:ℕ):ℤ) (d*D) _
    (Nat.mul_pos hd0 hD0) (by simpa only [Int.natAbs_natCast] using hs) hden

end MetricKMedianRecovery.RationalHeight

end OAI


namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility
open scoped Matrix

lemma advance_upper {n : ℕ} (T t : ℕ) (ht : t≤T) (rows : List (Row n)) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef)
    (hlo : (realMatrix S.shape-(1/3:ℝ)^t • (1:Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    ((2:ℝ) • realMatrix S.shape-realMatrix (advance (gridDenominator n T) rows S).shape).PosSemidef := by
  unfold advance
  split
  · simpa only [one_smul] using form_scalar_mono _ hS.posSemidef 1 2 (by norm_num)
  · split_ifs with ha
    · simpa only [one_smul] using form_scalar_mono _ hS.posSemidef 1 2 (by norm_num)
    · apply stepShape_upper _ (gridDenominator_pos n T (by omega)) _ _ (by simpa using hn) hS ha
        ((1/3:ℝ)^(T+1))
        (inflatedShape_precision _ _ (by simpa using hn) hS ha t T ht hlo)
      simpa only [Fintype.card_fin] using (gridDenominator_precision n T (by omega)).le

lemma iterate_shape_upper {n : ℕ} (T : ℕ) (rows : List (Row n)) (S : State n)
    (hn : 2≤n) (hS : (realMatrix S.shape).PosDef) (h0 : (realMatrix S.shape-1).PosSemidef)
    (t : ℕ) (ht : t≤T) :
    ((2:ℝ)^t • realMatrix S.shape-realMatrix (iterate (gridDenominator n T) rows S t).shape).PosSemidef := by
  induction t with
  | zero => simp only [iterate,pow_zero,one_smul,sub_self]; exact PosSemidef.zero
  | succ t ih =>
    have hi := ih (by omega)
    have hp := iterate_pos _ (gridDenominator_pos n T (by omega)) rows S hn hS t
    have hl := iterate_shape_lower _ (gridDenominator_pos n T (by omega)) rows S hn hS h0 t
    have ha := advance_upper T t (by omega) rows _ hn hp hl
    have hs := form_le_smul _ _ hi 2 (by norm_num)
    rw [smul_smul,←pow_succ'] at hs
    exact form_le_trans _ _ _ ha hs

lemma iterate_shape_entry_bound (n T R : ℕ) (rows : List (Row n)) (hn : 2≤n) (hR : 1≤R)
    (t : ℕ) (ht : t≤T) (i j : Fin n) :
    |(iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).shape i j|≤(2:ℚ)^t*(R:ℚ)^2 := by
  have hRq : (1:ℚ)≤R := by exact_mod_cast hR
  have hp := iterate_pos _ (gridDenominator_pos n T (by omega)) rows _ hn
    (initial_pos n R (by positivity)) t
  have hb := iterate_shape_upper T rows _ hn (initial_pos n R (by positivity))
    (initial_shape_lower n R hRq) t ht
  rw [initial_realShape,smul_smul] at hb
  have hd (k : Fin n) : realMatrix (iterate (gridDenominator n T) rows (Ellipsoid.initialState n R) t).shape k k
      ≤(2:ℝ)^t*(R:ℝ)^2 := by
    have hh := quad_nonneg _ hb (Pi.single k 1)
    rw [quad_single] at hh
    simpa only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      Rat.cast_natCast,sub_nonneg] using hh
  have hh := entry_bound_of_diagonal _ hp.posSemidef _ hd i j
  change |((iterate (gridDenominator n T) rows (Ellipsoid.initialState n R) t).shape i j:ℝ)|≤_ at hh
  exact_mod_cast hh

def OnGrid (D : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, q=(z:ℚ)/(D:ℚ)

lemma onGrid_den (D : ℕ) (hD : 0<D) (q : ℚ) (h : OnGrid D q) : q.den≤D := by
  obtain ⟨z,rfl⟩ := h
  have hh := Rat.den_dvd z (D:ℤ)
  rw [←Rat.intCast_div_eq_divInt] at hh
  simp only [Int.cast_natCast] at hh
  exact Nat.le_of_dvd hD (Int.natCast_dvd_natCast.mp hh)

lemma gridShape_onGrid {n : ℕ} (D : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    OnGrid D (gridShape D A i j) := by
  by_cases hij : i=j
  · subst j
    refine ⟨⌊(D:ℚ)*A i i⌋+(n:ℤ),?_⟩
    simp only [gridShape,Matrix.add_apply,gridMatrix,gridFloor,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,Fintype.card_fin,Int.cast_add,Int.cast_natCast]
    exact (add_div _ _ _).symm
  · refine ⟨⌊(D:ℚ)*A i j⌋,?_⟩
    simp [gridShape,gridMatrix,gridFloor,hij]

lemma initial_onGrid (n D R : ℕ) (hD : 0<D) (i j : Fin n) :
    OnGrid D ((Ellipsoid.initialState n (R:ℚ)).shape i j) := by
  have hDq : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
  by_cases hij : i=j
  · subst j
    refine ⟨(D:ℤ)*(R:ℤ)^2,?_⟩
    simp only [initialState,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    field_simp
  · refine ⟨0,?_⟩
    simp [initialState,hij]

lemma iterate_onGrid {n : ℕ} (D : ℕ) (rows : List (Row n)) (S : State n)
    (hS : ∀ i j,OnGrid D (S.shape i j)) (t : ℕ) :
    ∀ i j,OnGrid D ((iterate D rows S t).shape i j) := by
  induction t with
  | zero => exact hS
  | succ t ih =>
    intro i j
    simp only [iterate,advance]
    split
    · exact ih i j
    · split_ifs
      · exact ih i j
      · exact gridShape_onGrid D _ i j

lemma numerator_bound (q : ℚ) (D K : ℕ) (hd : q.den≤D) (hq : |q|≤(K:ℚ)) :
    q.num.natAbs≤K*D := by
  have he : (q.num.natAbs:ℚ)=|q| *(q.den:ℚ) := by
    have hm : (q.num:ℚ)=q*(q.den:ℚ) :=
      (div_eq_iff (by exact_mod_cast q.den_nz)).mp (Rat.num_div_den q)
    rw [Nat.cast_natAbs,Int.cast_abs,hm,abs_mul,abs_of_nonneg (by positivity : (0:ℚ)≤q.den)]
  have hh : (q.num.natAbs:ℚ)≤(K:ℚ)*(D:ℚ) := by
    rw [he]
    exact mul_le_mul hq (by exact_mod_cast hd) (by positivity) (by positivity)
  exact_mod_cast hh

theorem iterate_shape_height (n T R r : ℕ) (rows : List (Row n)) (hn : 2≤n) (hR : 1≤R)
    (hRr : R≤2^r) (t : ℕ) (ht : t≤T) (i j : Fin n) :
    let q := (iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).shape i j
    q.den≤2^(4+3*n+2*(T+1)) ∧
    q.num.natAbs≤2^(T+2*r+(4+3*n+2*(T+1))) := by
  dsimp only
  have hD := gridDenominator_pos n T (by omega)
  have hg := iterate_onGrid (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ))
    (initial_onGrid n _ R hD) t i j
  have hd := onGrid_den _ hD _ hg
  refine ⟨hd.trans (gridDenominator_size n T),?_⟩
  have hv := iterate_shape_entry_bound n T R rows hn hR t ht i j
  have hv' : |(iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).shape i j|
      ≤((2^t*R^2:ℕ):ℚ) := by exact_mod_cast hv
  have hnum := numerator_bound _ _ _ hd hv'
  have hpow : 2^t*R^2≤2^(T+2*r) := by
    calc
      _ ≤2^T*(2^r)^2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ht)
        (Nat.pow_le_pow_left hRr 2)
      _ = _ := by rw [←pow_mul,←pow_add]; congr 1; omega
  exact hnum.trans ((Nat.mul_le_mul hpow (gridDenominator_size n T)).trans_eq (pow_add _ _ _).symm)

end MetricKMedianRecovery.Ellipsoid

end OAI


namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility RationalHeight
open scoped Matrix BigOperators

def vectorHeight (n h a : ℕ) : ℕ := n*(h+a+1)
def quadHeight (n h a : ℕ) : ℕ := n*(a+vectorHeight n h a+1)
def rootHeight (n h a : ℕ) : ℕ := 2*quadHeight n h a+2*(5+n)+1
def incrementHeight (n h a : ℕ) : ℕ := n+1+rootHeight n h a+vectorHeight n h a

def storedShapeHeight (n T r : ℕ) : ℕ := T+2*r+(4+3*n+2*(T+1))

lemma mulVec_height {n h a : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ)
    (hH : ∀ i j,Height (H i j) h) (hv : ∀ i,Height (v i) a) (i : Fin n) :
    Height ((H *ᵥ v) i) (vectorHeight n h a) := by
  simpa only [Matrix.mulVec,dotProduct,Fintype.card_fin,vectorHeight] using
    RationalHeight.sum (fun j => H i j*v j) (h+a) (fun j => (hH i j).mul (hv j))

lemma rationalQuad_height {n h a : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ)
    (hH : ∀ i j,Height (H i j) h) (hv : ∀ i,Height (v i) a) :
    Height (rationalQuad H v) (quadHeight n h a) := by
  simpa only [rationalQuad,dotProduct,Fintype.card_fin,quadHeight] using
    RationalHeight.sum (fun i => v i*(H *ᵥ v) i) (a+vectorHeight n h a)
      (fun i => (hv i).mul (mulVec_height H v hH hv i))

lemma rationalRootUpper_height {q : ℚ} {b n : ℕ} (hq : Height q b) (hn : 0<n) :
    Height (rationalRootUpper (32*n) q) (2*b+2*(5+n)+1) := by
  have hD : 32*n≤2^(5+n) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left 32 (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n)))
  exact RationalHeight.sqrtFraction q.num.natAbs q.den (32*n) b (5+n)
    hq.1 hq.2 hD q.den_pos (by omega)

lemma center_increment_height {n h a : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ)
    (hH : ∀ i j,Height (H i j) h) (hv : ∀ i,Height (v i) a) (hn : 0<n) (i : Fin n) :
    Height ((1/(((n:ℚ)+1)*rationalRootUpper (32*n) (rationalQuad H v)))*(H *ᵥ v) i)
      (incrementHeight n h a) := by
  have hroot := rationalRootUpper_height (rationalQuad_height H v hH hv) hn
  have hd : Height ((n:ℚ)+1) (n+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using RationalHeight.natCast (n+1) (n+1)
      (Nat.le_of_lt (Nat.lt_two_pow_self (n:=n+1)))
  simpa only [one_div,rootHeight,incrementHeight] using
    (hd.mul hroot).inv.mul (mulVec_height H v hH hv i)

lemma iterate_shape_Height (n T R r : ℕ) (rows : List (Row n)) (hn : 2≤n) (hR : 1≤R)
    (hRr : R≤2^r) (t : ℕ) (ht : t≤T) (i j : Fin n) :
    Height ((iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).shape i j)
      (storedShapeHeight n T r) := by
  have hh := iterate_shape_height n T R r rows hn hR hRr t ht i j
  exact ⟨hh.2,hh.1.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp [storedShapeHeight]; omega))⟩

theorem iterate_center_height (n T R r a : ℕ) (rows : List (Row n))
    (hn : 2≤n) (hR : 1≤R) (hRr : R≤2^r)
    (hrows : ∀ v∈rows, ∀ i,Height (v.coeff i) a) (t : ℕ) (ht : t≤T) (i : Fin n) :
    Height ((iterate (gridDenominator n T) rows (Ellipsoid.initialState n (R:ℚ)) t).center i)
      (t*(incrementHeight n (storedShapeHeight n T r) a+1)) := by
  induction t with
  | zero => exact RationalHeight.zero _
  | succ t ih =>
    have hc := ih (by omega)
    have hs := iterate_shape_Height n T R r rows hn hR hRr t (by omega)
    simp only [iterate,advance]
    split
    · exact hc.mono (Nat.mul_le_mul_right _ (by omega))
    · rename_i v hv
      split_ifs
      · exact hc.mono (Nat.mul_le_mul_right _ (by omega))
      · have hi := center_increment_height _ v.coeff hs
          (hrows v ((badRow_some _ _ _ hv).1)) (by omega) i
        have hh := hc.sub hi
        simp only [rationalStepCenter,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Fintype.card_fin]
        convert hh using 1
        ring

end MetricKMedianRecovery.Ellipsoid

end OAI

namespace CorrelationClustering.Astra.UnitBox

open OAI.MetricKMedianRecovery
open Ellipsoid RationalHeight

theorem beam_coeff (q : Question) :
    ∀ v ∈ opalRows (opalHeight q) q, ∀ i, Height (v.coeff i) ((opalHeight q).log2+1) := by
  have b := dataHeight_bounds (padMatrix q.coeff) q.rhs 1
  rw [opal_data] at b
  have d := bounded_data_bound _ _ _ _ b.1 b.2.1 b.2.2
  intro v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  suffices h : ∀ u ∈ boundedRows (padMatrix q.coeff) q.rhs 1, ∀ i,
      Height (u.coeff i) ((opalHeight q).log2+1) from h r hr
  refine (boundedRows_all _ _ _ (fun u => ∀ i, Height (u.coeff i) ((opalHeight q).log2+1))).mpr ?_
  intro k i
  have h : (boundedMatrix (padMatrix q.coeff) k i).natAbs ≤ opalHeight q := by
    apply Int.ofNat_le.mp
    simpa only [Int.natCast_natAbs] using d.1 k i
  simp [integerRow,Height]
  exact ⟨h.trans (Nat.lt_log2_self (n := opalHeight q)).le, by exact Nat.succ_le_of_lt (by positivity)⟩

theorem beam_state (q : Question) (T t : ℕ) (ht : t ≤ T) (i j : Fin (q.cols+2)) :
    let n := q.cols+2
    let s := iterate (gridDenominator n T) (opalRows (opalHeight q) q)
      (Ellipsoid.initialState n ((n:ℚ)*(1+1))) t
    let h := storedShapeHeight n T (radiusLog n 1)
    Height (s.shape i j) h ∧
      Height (s.center i) (t*(incrementHeight n h ((opalHeight q).log2+1)+1)) := by
  let n := q.cols+2
  have hr : n*2 ≤ 2^(radiusLog n 1) := (Nat.lt_log2_self (n := n*2)).le
  have a := iterate_shape_Height n T (n*2) _ (opalRows (opalHeight q) q)
    (by omega) (by omega) hr t ht i j
  have b := iterate_center_height n T (n*2) _ _ _ (by omega) (by omega) hr (beam_coeff q) t ht i
  simpa only [Nat.cast_mul,Nat.cast_ofNat,one_add_one_eq_two] using And.intro a b

end CorrelationClustering.Astra.UnitBox

#print axioms OAI.MetricKMedianRecovery.RationalHeight.Height
#print axioms OAI.MetricKMedianRecovery.RationalHeight.Height.mono
#print axioms OAI.MetricKMedianRecovery.RationalHeight.zero
#print axioms OAI.MetricKMedianRecovery.RationalHeight.of_fraction
#print axioms OAI.MetricKMedianRecovery.RationalHeight.natCast
#print axioms OAI.MetricKMedianRecovery.RationalHeight.Height.neg
#print axioms OAI.MetricKMedianRecovery.RationalHeight.Height.add
#print axioms OAI.MetricKMedianRecovery.RationalHeight.Height.sub
#print axioms OAI.MetricKMedianRecovery.RationalHeight.Height.mul
#print axioms OAI.MetricKMedianRecovery.RationalHeight.Height.inv
#print axioms OAI.MetricKMedianRecovery.RationalHeight.Height.div
#print axioms OAI.MetricKMedianRecovery.RationalHeight.Height.pow
#print axioms OAI.MetricKMedianRecovery.RationalHeight.sum
#print axioms OAI.MetricKMedianRecovery.RationalHeight.sqrtFraction
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.advance_upper
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_shape_upper
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_shape_entry_bound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.OnGrid
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.onGrid_den
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.gridShape_onGrid
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.initial_onGrid
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_onGrid
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.numerator_bound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_shape_height
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.vectorHeight
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.quadHeight
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rootHeight
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.incrementHeight
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.storedShapeHeight
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.mulVec_height
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalQuad_height
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.rationalRootUpper_height
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.center_increment_height
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_shape_Height
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.iterate_center_height
#print axioms CorrelationClustering.Astra.UnitBox.beam_coeff
#print axioms CorrelationClustering.Astra.UnitBox.beam_state
