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
import PBird
namespace OAI

namespace MetricKMedianRecovery.BirdInteger
open Matrix Function
open scoped BigOperators

def iterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => A
  | t+1 => BirdDet.Spec.stepEntry A (iterate A t)

lemma sum_natAbs_bound {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℤ) (B : ℕ)
    (hf : ∀ i∈s,(f i).natAbs≤B) : (∑ i∈s,f i).natAbs≤n*B := by
  calc
    _ ≤ ∑ i∈s,(f i).natAbs := by
      apply Int.ofNat_le.mp
      simpa only [Nat.cast_sum,Int.natCast_natAbs] using Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i∈s,B := Finset.sum_le_sum hf
    _ = s.card*B := by simp
    _ ≤ n*B := Nat.mul_le_mul_right B (by simpa using s.card_le_univ)

lemma step_height {n a b : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j,(A i j).natAbs≤2^a) (hF : ∀ i j,(F i j).natAbs≤2^b) (i j : Fin n) :
    (BirdDet.Spec.stepEntry A F i j).natAbs≤2^(a+b+n+1) := by
  have hd := sum_natAbs_bound (Finset.Ioi i) (fun k => F k k) (2^b) (fun k _ => hF k k)
  have hs := sum_natAbs_bound (Finset.Ioi i) (fun k => F i k*A k j) (2^b*2^a)
    (fun k _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hF i k) (hA k j))
  calc
    _ ≤ (∑ k∈Finset.Ioi i,F k k).natAbs*(A i j).natAbs+
        (∑ k∈Finset.Ioi i,F i k*A k j).natAbs := by
      simpa only [BirdDet.Spec.stepEntry_eq,Matrix.of_apply,Int.natAbs_mul,Int.natAbs_neg] using
        Int.natAbs_add_le (-(∑ k∈Finset.Ioi i,F k k)*A i j) (∑ k∈Finset.Ioi i,F i k*A k j)
    _ ≤ (n*2^b)*2^a+n*(2^b*2^a) := Nat.add_le_add (Nat.mul_le_mul hd (hA i j)) hs
    _ ≤ (2^n*2^b)*2^a+2^n*(2^b*2^a) := by
      gcongr <;> exact Nat.le_of_lt Nat.lt_two_pow_self
    _ = _ := by simp only [pow_add,pow_one]; ring

theorem iterate_height {n a : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j,(A i j).natAbs≤2^a) (t : ℕ) (i j : Fin n) :
    (iterate A t i j).natAbs≤2^((t+1)*a+t*(n+1)) := by
  induction t generalizing i j with
  | zero => simpa [iterate] using hA i j
  | succ t ih =>
    simp only [iterate]
    convert step_height A (iterate A t) hA (fun i j => ih i j) i j using 1
    congr 1
    ring

end MetricKMedianRecovery.BirdInteger

end OAI
namespace OAI

namespace MetricKMedianRecovery.BirdRational
open Matrix RationalHeight
open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]

def commonDen (q : J → ℚ) : ℤ := ∏ i, ((q i).den:ℤ)
def scaled (q : J → ℚ) (i : J) : ℤ :=
  (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den:ℤ)

omit [DecidableEq J] in
lemma commonDen_pos (q : J → ℚ) : 0<commonDen q := by
  exact Finset.prod_pos (fun i _ => by exact_mod_cast (q i).den_pos)

lemma scaled_cast (q : J → ℚ) (i : J) :
    (scaled q i:ℚ)=(commonDen q:ℚ)*q i := by
  have hh : commonDen q = (q i).den * ∏ j ∈ Finset.univ.erase i, ((q j).den:ℤ) :=
    (Finset.mul_prod_erase Finset.univ (fun j => ((q j).den:ℤ)) (Finset.mem_univ i)).symm
  have hn : ((q i).den:ℚ)≠0 := by exact_mod_cast (q i).den_nz
  calc
    _ = (commonDen q:ℚ)*((q i).num/(q i).den) := by
      rw [hh]
      unfold scaled
      push_cast
      field_simp; ring
    _ = _ := by rw [Rat.num_div_den]

lemma scaled_height (q : J → ℚ) (a : ℕ) (hq : ∀ i,Height (q i) a) (i : J) :
    (scaled q i).natAbs≤2^((Fintype.card J+1)*a) := by
  have hp : (∏ j∈Finset.univ.erase i,((q j).den:ℤ)).natAbs≤2^(Fintype.card J*a) := by
    rw [show (∏ j∈Finset.univ.erase i,((q j).den:ℤ)).natAbs =
      ∏ j∈Finset.univ.erase i,((q j).den:ℤ).natAbs from map_prod Int.natAbsHom _ _]
    calc
      _ ≤ ∏ _j∈Finset.univ.erase i,2^a := by
        refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
        intro j _
        simpa only [Int.natAbs_natCast] using (hq j).2
      _ = 2^((Finset.univ.erase i).card*a) := by rw [Finset.prod_const,←pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right a (Finset.card_le_univ _))
  rw [scaled,Int.natAbs_mul]
  calc
    _ ≤ 2^a*2^(Fintype.card J*a) := Nat.mul_le_mul (hq i).1 hp
    _ = _ := by rw [←pow_add]; congr 1; ring

lemma intCast_height (z : ℤ) (a : ℕ) (hz : z.natAbs≤2^a) : Height (z:ℚ) a := by
  constructor
  · simpa using hz
  · simpa using (one_le_pow₀ (by norm_num : (1:ℕ)≤2) : 1≤2^a)

end MetricKMedianRecovery.BirdRational

end OAI
namespace OAI

namespace MetricKMedianRecovery.BirdRationalIteration
open Matrix RationalHeight
open scoped BigOperators

def iterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (t : ℕ) :=
  (BirdDet.Spec.stepEntry A)^[t] A
lemma iterate_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : iterate A 0=A := rfl
lemma iterate_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (t : ℕ) :
    iterate A (t+1)=BirdDet.Spec.stepEntry A (iterate A t) := by
  exact Function.iterate_succ_apply' ..
lemma step_smul {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℚ) (c d : ℚ) :
    BirdDet.Spec.stepEntry (c • A) (d • F)=(c*d) • BirdDet.Spec.stepEntry A F := by
  ext i j
  have hs : (∑ k∈Finset.Ioi i,(d*F i k)*(c*A k j))=
      (c*d)*∑ k∈Finset.Ioi i,F i k*A k j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [BirdDet.Spec.stepEntry_eq,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    ←Finset.mul_sum,hs]
  ring
lemma iterate_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) (t : ℕ) :
    iterate (c • A) t=c^(t+1) • iterate A t := by
  induction t with
  | zero => simp only [iterate_zero,Nat.zero_add,pow_one]
  | succ t ih =>
    rw [iterate_succ,ih,step_smul,iterate_succ]
    congr 1
    simp only [pow_succ]
    ring
lemma step_cast {n : ℕ} (A F : Matrix (Fin n) (Fin n) ℤ) :
    (BirdDet.Spec.stepEntry A F).map (Int.cast : ℤ→ℚ)=
      BirdDet.Spec.stepEntry (A.map (Int.cast : ℤ→ℚ)) (F.map (Int.cast : ℤ→ℚ)) := by
  ext i j
  simp only [Matrix.map_apply,BirdDet.Spec.stepEntry_eq,Matrix.of_apply,Int.cast_add,
    Int.cast_mul,Int.cast_neg,Int.cast_sum]
lemma iterate_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) :
    (BirdInteger.iterate A t).map (Int.cast : ℤ→ℚ)=iterate (A.map (Int.cast : ℤ→ℚ)) t := by
  induction t with
  | zero => simp only [BirdInteger.iterate,iterate_zero]
  | succ t ih =>
    simp only [BirdInteger.iterate,step_cast,ih,iterate_succ]

def flat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Fin n×Fin n → ℚ := fun p=>A p.1 p.2
def integral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j=>BirdRational.scaled (flat A) (i,j)
lemma integral_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    (integral A).map (Int.cast : ℤ→ℚ)=(BirdRational.commonDen (flat A):ℚ) • A := by
  ext i j
  exact BirdRational.scaled_cast (flat A) (i,j)
lemma commonDen_height {n a : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j,Height (A i j) a) :
    (BirdRational.commonDen (flat A)).natAbs≤2^((n*n)*a) := by
  unfold BirdRational.commonDen
  rw [show (∏ i,((flat A i).den:ℤ)).natAbs=∏ i,((flat A i).den:ℤ).natAbs from map_prod Int.natAbsHom _ _]
  calc
    _ ≤ ∏ _p : Fin n×Fin n,2^a := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _=>by
      simpa only [Int.natAbs_natCast,flat] using (hA p.1 p.2).2)
    _ = _ := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,←pow_mul]; congr 1; ring

lemma iterate_height {n a : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j,Height (A i j) a) (t : ℕ) (i j : Fin n) :
    Height (iterate A t i j) ((t+1)*((2*n*n+1)*a)+t*(n+1)) := by
  let Z := integral A
  let D := BirdRational.commonDen (flat A)
  have hD : (D:ℚ)≠0 := by exact_mod_cast (BirdRational.commonDen_pos (flat A)).ne'
  have hZ : ∀ i j,(Z i j).natAbs≤2^((n*n+1)*a) := by
    intro i j
    simpa only [Fintype.card_prod,Fintype.card_fin,Z,integral] using
      BirdRational.scaled_height (flat A) a (fun p=>hA p.1 p.2) (i,j)
  have hi := BirdInteger.iterate_height Z hZ t i j
  have he : ((BirdInteger.iterate Z t i j:ℤ):ℚ)=(D:ℚ)^(t+1)*iterate A t i j := by
    have hh := congrFun (congrFun (iterate_cast Z t) i) j
    rw [show Z.map (Int.cast : ℤ→ℚ)=(D:ℚ) • A from integral_cast A,iterate_smul] at hh
    exact hh
  have hf : iterate A t i j=((BirdInteger.iterate Z t i j:ℤ):ℚ)/(D:ℚ)^(t+1) := by
    rw [he,mul_div_cancel_left₀ _ (pow_ne_zero _ hD)]
  rw [hf]
  have hnum := BirdRational.intCast_height (BirdInteger.iterate Z t i j) _ hi
  have hden := (BirdRational.intCast_height D _ (commonDen_height A hA)).pow (t+1)
  convert hnum.div hden using 1; ring
def determinant : {n : ℕ} → Matrix (Fin n) (Fin n) ℚ → ℚ
  | 0, _ => 1
  | n+1, A => (-1)^n * iterate A n 0 0
lemma determinant_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : determinant A=A.det := by
  rw [BirdDet.birdDetSpec_eq_det]
  cases n with
  | zero => rfl
  | succ k => simp only [determinant,BirdDet.Spec.birdDetSpec_succ,iterate]
end MetricKMedianRecovery.BirdRationalIteration
end OAI

#print axioms OAI.MetricKMedianRecovery.BirdInteger.iterate
#print axioms OAI.MetricKMedianRecovery.BirdInteger.sum_natAbs_bound
#print axioms OAI.MetricKMedianRecovery.BirdInteger.step_height
#print axioms OAI.MetricKMedianRecovery.BirdInteger.iterate_height
#print axioms OAI.MetricKMedianRecovery.BirdRational.commonDen
#print axioms OAI.MetricKMedianRecovery.BirdRational.scaled
#print axioms OAI.MetricKMedianRecovery.BirdRational.commonDen_pos
#print axioms OAI.MetricKMedianRecovery.BirdRational.scaled_cast
#print axioms OAI.MetricKMedianRecovery.BirdRational.scaled_height
#print axioms OAI.MetricKMedianRecovery.BirdRational.intCast_height
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.iterate
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.iterate_zero
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.iterate_succ
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.step_smul
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.iterate_smul
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.step_cast
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.iterate_cast
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.flat
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.integral
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.integral_cast
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.commonDen_height
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.iterate_height
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.determinant
#print axioms OAI.MetricKMedianRecovery.BirdRationalIteration.determinant_eq
