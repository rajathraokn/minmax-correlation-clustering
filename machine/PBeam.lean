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
import PLens
open CorrelationClustering.Astra.UnitBox


namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility
open scoped Matrix

lemma realMatrix_one {V : Type*} [DecidableEq V] :
    realMatrix (1:Matrix V V ℚ)=(1:Matrix V V ℝ) := by
  ext i j
  by_cases h : i=j <;> simp [realMatrix,Matrix.one_apply,h]

def initialState (n : ℕ) (R : ℚ) : State n := ⟨(R^2) • 1,0⟩

lemma initial_realShape (n : ℕ) (R : ℚ) :
    realMatrix (initialState n R).shape=(R:ℝ)^2 • (1:Matrix (Fin n) (Fin n) ℝ) := by
  simp only [initialState,real_smul_matrix,realMatrix_one,Rat.cast_pow]

lemma initial_pos (n : ℕ) (R : ℚ) (hR : 0<R) :
    (realMatrix (initialState n R).shape).PosDef := by
  rw [initial_realShape]
  exact iris_positive Matrix.PosDef.one (sq_pos_of_pos (Rat.cast_pos.mpr hR))

lemma initial_shape_lower (n : ℕ) (R : ℚ) (hR : 1≤R) :
    (realMatrix (initialState n R).shape-1).PosSemidef := by
  rw [initial_realShape]
  have hRr : (1:ℝ)≤(R:ℝ) := by exact_mod_cast hR
  simpa only [one_smul] using form_scalar_mono (1:Matrix (Fin n) (Fin n) ℝ)
    Matrix.PosSemidef.one 1 ((R:ℝ)^2) (by nlinarith)

lemma initial_inverse (n : ℕ) (R : ℚ) (hR : 0<R) :
    (realMatrix (initialState n R).shape)⁻¹=
      (1/(R:ℝ)^2) • (1:Matrix (Fin n) (Fin n) ℝ) := by
  rw [initial_realShape,inv_smul_real _ Matrix.PosDef.one _
    (pow_ne_zero _ (Rat.cast_ne_zero.mpr hR.ne')),inv_one,one_div]

lemma initial_inverse_det (n : ℕ) (R : ℚ) (hR : 0<R) :
    (realMatrix (initialState n R).shape)⁻¹.det=(1/(R:ℝ)^2)^n := by
  rw [initial_inverse n R hR,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]

lemma initial_contains_box (n : ℕ) (hn : 1≤n) (R : ℚ) (hR : 0<R) (B : ℝ)
    (hB : 0≤B) (hRB : (n:ℝ)*B≤(R:ℝ)) (x : Fin n → ℝ) (hx : ∀ i, |x i|≤B) :
    quad (realMatrix (initialState n R).shape)⁻¹ (x-realVector (initialState n R).center)≤1 := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hR' : 0<(R:ℝ) := Rat.cast_pos.mpr hR
  have hc : realVector (initialState n R).center=0 := by ext i; simp [initialState,realVector]
  rw [hc,sub_zero,initial_inverse n R hR,quad_smul_matrix,quad_one]
  have hs : sqNorm x≤(n:ℝ)*B^2 := by
    unfold sqNorm
    have hh := Finset.sum_le_sum (fun i (_hi : i∈(Finset.univ:Finset (Fin n))) =>
      sq_le_sq₀ (abs_nonneg (x i)) hB |>.mpr (hx i))
    simpa only [sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh
  have hrr : (n:ℝ)*B^2≤(R:ℝ)^2 := by
    have hnB : 0≤(n:ℝ)*B := mul_nonneg (by positivity) hB
    have hsq := (sq_le_sq₀ hnB hR'.le).mpr hRB
    nlinarith [mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (sq_nonneg B)]
  have hmul := mul_le_mul_of_nonneg_left (hs.trans hrr) (by positivity : 0≤1/(R:ℝ)^2)
  simpa only [one_div_mul_cancel (pow_ne_zero _ hR'.ne')] using hmul

lemma single_diameter_bound {n : ℕ} (x : Fin n → ℝ) (B r : ℝ) (hB : ∀ i, |x i|≤B)
    (hr : |r|≤1) (i j : Fin n) : |(x+r • (Pi.single i (1:ℝ) : Fin n → ℝ)) j|≤B+1 := by
  calc
    _ ≤ |x j|+|r*((Pi.single i (1:ℝ) : Fin n → ℝ) j)| := abs_add_le _ _
    _ ≤ B+1 := by
      apply add_le_add (hB j)
      by_cases he : j=i
      · subst j
        simpa using hr
      · simp [Pi.single_eq_of_ne he]

lemma initial_diameters (n : ℕ) (hn : 1≤n) (B : ℚ) (hB : 0≤B)
    (x : Fin n → ℝ) (hx : ∀ i, |x i|≤(B:ℝ)) (r : ℝ) (hr : 0<r) (hr1 : r≤1) :
    ∀ i, quad (realMatrix (initialState n ((n:ℚ)*(B+1))).shape)⁻¹
      (x+r • (Pi.single i 1 : Fin n → ℝ)-realVector (initialState n ((n:ℚ)*(B+1))).center)≤1 ∧
      quad (realMatrix (initialState n ((n:ℚ)*(B+1))).shape)⁻¹
      (x+(-r) • (Pi.single i 1 : Fin n → ℝ)-realVector (initialState n ((n:ℚ)*(B+1))).center)≤1 := by
  have hnq : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have hRq : 0<(n:ℚ)*(B+1) := mul_pos hnq (by linarith)
  have hB' : 0≤(B:ℝ)+1 := by exact_mod_cast (show (0:ℚ)≤B+1 by linarith)
  have hRB : (n:ℝ)*((B:ℝ)+1)≤((n:ℚ)*(B+1):ℚ) := by push_cast; rfl
  intro i
  constructor
  · exact initial_contains_box n hn _ hRq _ hB' hRB _
      (fun j => single_diameter_bound x (B:ℝ) r hx (by rwa [abs_of_pos hr]) i j)
  · exact initial_contains_box n hn _ hRq _ hB' hRB _
      (fun j => single_diameter_bound x (B:ℝ) (-r) hx (by rwa [abs_neg,abs_of_pos hr]) i j)

local instance {n : ℕ} (a : Option (Row n)) : Decidable (a = none) :=
  match a with
  | none => isTrue rfl
  | some _ => isFalse (by simp)

def weakSolve {n : ℕ} (rows : List (Row n)) (R : ℚ) (p s : ℕ) : Option (Fin n → ℚ) :=
  let T := iterationBudget n p s
  let c := (iterate (gridDenominator n T) rows (initialState n R) T).center
  if badRow rows c=none then some c else none

lemma weakSolve_sound {n : ℕ} (rows : List (Row n)) (R : ℚ) (p s : ℕ) (c : Fin n → ℚ)
    (hc : weakSolve rows R p s=some c) : ∀ r∈rows, r.Holds c := by
  dsimp only [weakSolve] at hc
  split_ifs at hc with hh
  · cases hc
    exact (badRow_none _ _).mp hh

lemma weakSolve_complete_diameters {n : ℕ} (rows : List (Row n)) (hn : 2≤n)
    (R : ℚ) (hR : 1≤R) (p s : ℕ) (r : ℝ) (hr : 0<r)
    (hRp : (R:ℝ)≤(2:ℝ)^s) (hrp : 1/r≤(2:ℝ)^p)
    (x : Fin n → ℝ) (hx : ∀ q∈rows, q.RealHolds x)
    (hdiam : ∀ i, (∀ q∈rows, q.RealHolds (x+r • (Pi.single i 1 : Fin n → ℝ))) ∧
      (∀ q∈rows, q.RealHolds (x+(-r) • (Pi.single i 1 : Fin n → ℝ))))
    (hinit : ∀ i, quad (realMatrix (initialState n R).shape)⁻¹
      (x+r • (Pi.single i 1 : Fin n → ℝ)-realVector (initialState n R).center)≤1 ∧
      quad (realMatrix (initialState n R).shape)⁻¹
      (x+(-r) • (Pi.single i 1 : Fin n → ℝ)-realVector (initialState n R).center)≤1) :
    ∃ c, weakSolve rows R p s=some c := by
  let T := iterationBudget n p s
  let D := gridDenominator n T
  let S := initialState n R
  have hRq : 0<R := lt_of_lt_of_le (by norm_num) hR
  have hRr : 0<(R:ℝ) := Rat.cast_pos.mpr hRq
  have hS := initial_pos n R hRq
  have h0 := initial_shape_lower n R hR
  have hD := gridDenominator_pos n T (by omega)
  have hvalid : ∀ q∈rows, q.Holds (iterate D rows S T).center := by
    by_contra hbad
    have hdet := iterate_block_growth rows S hn hS h0 (iterationBlocks n p s) hbad x hx
    have hM := (iterate_pos D hD rows S hn hS T).inv
    have hd := det_bound_of_diameters _ hM
      (x-realVector (iterate D rows S T).center) r hr (fun i => ?_)
    · have hb := determinant_budget n p s (R:ℝ) r hRr hr hRp hrp
      rw [initial_inverse_det n R hRq] at hdet
      simp only [Fintype.card_fin] at hd
      exact (not_lt_of_ge (hdet.trans hd)) hb
    · have hp := iterate_contains D hD rows S hn hS (x+r • (Pi.single i 1 : Fin n → ℝ)) (hdiam i).1 (hinit i).1 T
      have hm := iterate_contains D hD rows S hn hS (x+(-r) • (Pi.single i 1 : Fin n → ℝ)) (hdiam i).2 (hinit i).2 T
      have he (v : Fin n → ℝ) : x+v-realVector (iterate D rows S T).center=
          (x-realVector (iterate D rows S T).center)+v := by abel
      simpa only [he] using And.intro hp hm
  refine ⟨(iterate D rows S T).center,?_⟩
  exact if_pos ((badRow_none _ _).mpr hvalid)

lemma row_value_single {n : ℕ} (q : Row n) (x : Fin n → ℝ) (r : ℝ) (i : Fin n) :
    q.realValue (x+r • (Pi.single i 1 : Fin n → ℝ))=q.realValue x+r*(q.coeff i:ℝ) := by
  change realVector q.coeff ⬝ᵥ (x+r • (Pi.single i 1 : Fin n → ℝ))=realVector q.coeff ⬝ᵥ x+r*(q.coeff i:ℝ)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_single]
  simp [realVector]

lemma relaxed_diameter {n : ℕ} (eps H : ℚ) (rows : List (Row n))
    (hH : 0≤(H:ℝ)) (hcoeff : ∀ q∈rows, ∀ j, |(q.coeff j:ℝ)|≤(H:ℝ))
    (x : Fin n → ℝ) (hx : ∀ q∈rows, q.RealHolds x) (r : ℝ)
    (hr : |r| *(H:ℝ)≤(eps:ℝ)) (i : Fin n) :
    ∀ q∈relaxedRows eps rows, q.RealHolds (x+r • (Pi.single i 1 : Fin n → ℝ)) := by
  intro q hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  change a.realValue (x+r • (Pi.single i 1 : Fin n → ℝ))≤((a.bound+eps:ℚ):ℝ)
  rw [row_value_single]
  push_cast
  have hb := mul_le_mul_of_nonneg_left (hcoeff a ha i) (abs_nonneg r)
  have hab := le_abs_self (r*(a.coeff i:ℝ))
  rw [abs_mul] at hab
  have _ := hH
  exact add_le_add (hx a ha) (hab.trans (hb.trans hr))

theorem weakSolve_complete {n : ℕ} (rows : List (Row n)) (hn : 2≤n)
    (B H eps : ℚ) (hB : 0≤B) (hH : 1≤H) (heps : 0<eps) (heps1 : eps≤1)
    (p s : ℕ) (hRp : ((n:ℚ)*(B+1):ℚ)≤(2:ℚ)^s) (hrp : H/eps≤(2:ℚ)^p)
    (hcoeff : ∀ q∈rows, ∀ j, |q.coeff j|≤H)
    (x : Fin n → ℝ) (hx : ∀ q∈rows, q.RealHolds x) (hbox : ∀ i, |x i|≤(B:ℝ)) :
    ∃ c, weakSolve (relaxedRows eps rows) ((n:ℚ)*(B+1)) p s=some c := by
  let r : ℝ := (eps:ℝ)/(H:ℝ)
  have hHp : 0<(H:ℝ) := by exact_mod_cast (show (0:ℚ)<H by linarith)
  have hep : 0<(eps:ℝ) := Rat.cast_pos.mpr heps
  have hr : 0<r := div_pos hep hHp
  have hr1 : r≤1 := (div_le_one hHp).mpr (by exact_mod_cast (show eps≤H by linarith))
  have hR : (1:ℚ)≤(n:ℚ)*(B+1) := by
    have hnq : (1:ℚ)≤n := by exact_mod_cast (show 1≤n by omega)
    nlinarith
  have hpr : 1/r≤(2:ℝ)^p := by
    have hh : ((H/eps:ℚ):ℝ)≤((2:ℚ)^p:ℚ) := by exact_mod_cast hrp
    simpa only [r,one_div_div,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hh
  have hcoef : ∀ q∈rows, ∀ j, |(q.coeff j:ℝ)|≤(H:ℝ) := by
    intro q hq j
    exact_mod_cast hcoeff q hq j
  have heq : r*(H:ℝ)=(eps:ℝ) := div_mul_cancel₀ _ hHp.ne'
  apply weakSolve_complete_diameters _ hn _ hR p s r hr (by exact_mod_cast hRp) hpr x
    (relaxedRows_feasible eps heps.le rows x hx) _ (initial_diameters n (by omega) B hB x hbox r hr hr1)
  intro i
  constructor
  · exact relaxed_diameter eps H rows hHp.le hcoef x hx r (by rw [abs_of_pos hr,heq]) i
  · exact relaxed_diameter eps H rows hHp.le hcoef x hx (-r) (by rw [abs_neg,abs_of_pos hr,heq]) i

end MetricKMedianRecovery.Ellipsoid

end OAI

namespace OAI

namespace MetricKMedianRecovery.Ellipsoid
open Matrix RationalLinearFeasibility PolytopeCertificate
open scoped BigOperators

def integerDecide {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B H : ℕ) : Bool :=
  (weakSolve (relaxedRows (gapEpsilon m n H) (boundedRows A b B))
    ((n:ℚ)*(B+1)) (precisionLog m n H) (radiusLog n B)).isSome

lemma precisionLog_bound (m n H : ℕ) (hH : 1≤H) :
    (H:ℚ)/gapEpsilon m n H≤(2:ℚ)^(precisionLog m n H) := by
  have hh : (2*gapDenominator m n H*H:ℕ)<2^(precisionLog m n H) := Nat.lt_log2_self
  have hcast : (2:ℚ)*(gapDenominator m n H)*H≤(2:ℚ)^(precisionLog m n H) := by exact_mod_cast hh.le
  have hQ : (gapDenominator m n H:ℚ)≠0 := by exact_mod_cast (gapDenominator_pos m n H hH).ne'
  convert hcast using 1
  dsimp only [gapEpsilon]
  field_simp; ring

lemma radiusLog_bound (n B : ℕ) : (n:ℚ)*(B+1)≤(2:ℚ)^(radiusLog n B) := by
  exact_mod_cast (Nat.lt_log2_self (n:=n*(B+1))).le

theorem integerDecide_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (B H : ℕ) (hn : 2≤n) (hBH : B+1≤H) (hA : ∀ r j, |A r j|≤(H:ℤ)) (hb : ∀ r, |b r|≤(H:ℤ)) :
    integerDecide A b B H=true ↔
      ∃ x : Fin n → ℝ, (∀ r, (∑ j, (A r j:ℝ)*x j)≤(b r:ℝ)) ∧ (∀ j, |x j|≤(B:ℝ)) := by
  have hH : 1≤H := by omega
  have heps := gapEpsilon_bounds m n H hH
  have hdata := bounded_data_bound A b B H hBH hA hb
  constructor
  · intro hyes
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp hyes
    have hrows := weakSolve_sound _ _ _ _ c hc
    have ha : ∀ r, (∑ j, (boundedMatrix A r j:ℝ)*(c j:ℝ))≤
        (boundedBounds b B r:ℝ)+(gapEpsilon m n H:ℝ) := by
      have hall : ∀ q∈boundedRows A b B, (relaxedRow (gapEpsilon m n H) q).Holds c := by
        intro q hq
        exact hrows _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
      have hh := (boundedRows_all A b B _).mp hall
      intro r
      have ht := (Row.realHolds_cast _ c).mpr (hh r)
      simpa only [relaxedRow,integerRow,Row.RealHolds,Row.realValue,Rat.cast_intCast,Rat.cast_add] using ht
    have hcbox : ∀ j, -((B+1:ℕ):ℝ)≤(c j:ℝ) ∧ (c j:ℝ)≤((B+1:ℕ):ℝ) := by
      intro j
      have hp := ha (.inr (true,j))
      have hm := ha (.inr (false,j))
      simp only [boundedMatrix,boundedBounds] at hp hm
      simp at hp hm
      have hepr : (gapEpsilon m n H:ℝ)≤1 := by exact_mod_cast heps.2.1
      push_cast
      constructor <;> linarith
    obtain ⟨y,hy,_⟩ := approximate_implies_feasible (boundedMatrix A) (boundedBounds b B)
      (B+1) H (by positivity) (by exact_mod_cast hH) hdata.1 hdata.2 (gapEpsilon m n H:ℝ)
      (by exact_mod_cast heps.1.le) (by exact_mod_cast (heps.2.1.trans (by exact_mod_cast hH : (1:ℚ)≤H)))
      (by
        rw [gapDenominator_cast m n B H hBH]
        have hh := (Rat.cast_lt (K:=ℝ)).mpr heps.2.2
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Int.cast_natCast] using hh) (fun j => (c j:ℝ))
      (by simpa only [Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_natCast,Int.cast_one] using hcbox) ha
    exact ⟨y,(bounded_region A b B y).mp hy⟩
  · rintro ⟨x,hx,hbox⟩
    have hcoeff : ∀ q∈boundedRows A b B, ∀ j, |q.coeff j|≤(H:ℚ) := by
      refine (boundedRows_all A b B (fun q => ∀ j, |q.coeff j|≤(H:ℚ))).mpr ?_
      intro r j
      change |((boundedMatrix A r j:ℤ):ℚ)|≤(H:ℚ)
      exact_mod_cast hdata.1 r j
    obtain ⟨c,hc⟩ := weakSolve_complete (boundedRows A b B) hn B H (gapEpsilon m n H)
      (by positivity) (by exact_mod_cast hH) heps.1 heps.2.1 (precisionLog m n H) (radiusLog n B)
      (radiusLog_bound n B) (precisionLog_bound m n H hH) hcoeff x
      ((rows_real_region A b B x).mpr ((bounded_region A b B x).mpr ⟨hx,hbox⟩))
      (by exact_mod_cast hbox)
    exact Option.isSome_iff_exists.mpr ⟨c,hc⟩

end MetricKMedianRecovery.Ellipsoid

end OAI

namespace CorrelationClustering.Astra.UnitBox

open OAI.MetricKMedianRecovery.Ellipsoid

def beamDecide (H : ℕ) (q : Question) :=
  integerDecide (padMatrix q.coeff) q.rhs 1 H

theorem beam_exact (q : Question) :
    beamDecide (opalHeight q) q = answer q := by
  have b := dataHeight_bounds (padMatrix q.coeff) q.rhs 1
  rw [opal_data] at b
  rw [Bool.eq_iff_iff,answer_spec,beamDecide,
    integerDecide_correct _ _ _ _ (by omega) b.1 b.2.1 b.2.2,pad_feasible]
  simp only [Feasible,Nat.cast_one]

theorem beam_policy (p : Policy) (k : ℕ) (h : List Bool) :
    opalScan beamDecide p k h = decisions p k h :=
  opal_scan beamDecide beam_exact p k h

theorem beam_prism {f : List Bool → List Bool}
    (run : ∀ q, f (prismEncoding q) = [beamDecide (opalHeight q) q]) :
    PrismWeak f := by
  intro q
  exact ⟨_,run q,by rw [beam_exact,opal_exact]⟩

end CorrelationClustering.Astra.UnitBox

#print axioms OAI.MetricKMedianRecovery.Ellipsoid.realMatrix_one
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.initialState
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.initial_realShape
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.initial_pos
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.initial_shape_lower
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.initial_inverse
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.initial_inverse_det
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.initial_contains_box
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.single_diameter_bound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.initial_diameters
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.weakSolve
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.weakSolve_sound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.weakSolve_complete_diameters
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.row_value_single
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.relaxed_diameter
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.weakSolve_complete
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.integerDecide
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.precisionLog_bound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.radiusLog_bound
#print axioms OAI.MetricKMedianRecovery.Ellipsoid.integerDecide_correct
#print axioms CorrelationClustering.Astra.UnitBox.beamDecide
#print axioms CorrelationClustering.Astra.UnitBox.beam_exact
#print axioms CorrelationClustering.Astra.UnitBox.beam_policy
#print axioms CorrelationClustering.Astra.UnitBox.beam_prism
