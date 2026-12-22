import Polylog.MatrixSolve
import Polylog.BudgetLog
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Port the integer determinant estimate from AstraProject.lean
and the normal-equation recovery from AstraTightRows.lean. Compute
signed solutions over the rationals. A replaced column satisfies
the same estimate as an ordinary Gram column. -/
namespace Polylog.Exact.Gram
open Matrix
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
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => bound _ _)
    _ = _ := by simp [Fintype.card_perm]


variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (T : Matrix I K ℤ) (c : I → ℤ)

def limit (m n M : ℕ) := n.factorial * (m*M^2)^n

def cast (A : Matrix I K ℤ) := A.map (Int.castRingHom ℚ)

def Unique := ∀ v, cast T *ᵥ v = 0 → v = 0

def Solution (x : K → ℚ) := cast T *ᵥ x = (Int.castRingHom ℚ) ∘ c

theorem regular (h : Unique T) : (Tᵀ * T).det ≠ 0 := by
  let f := Int.castRingHom ℚ
  let G := Tᵀ * T
  have mapG : G.map f = (T.map f)ᵀ * T.map f := by unfold G; rw [Matrix.map_mul]; rfl
  intro eq
  have zero : (G.map f).det = 0 := (f.map_det G).symm.trans (by rw [show G.det = 0 from eq,map_zero])
  obtain ⟨v,hv,null⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  have mem : v ∈ LinearMap.ker (G.map f).mulVecLin := null
  rw [mapG,Matrix.ker_mulVecLin_transpose_mul_self] at mem
  exact hv (h v mem)

theorem identity {x : K → ℚ} (sol : Solution T c x) (j : K) :
    (((Tᵀ * T).cramer (Tᵀ *ᵥ c) j : ℤ) : ℚ) = ((Tᵀ * T).det : ℚ) * x j := by
  let f := Int.castRingHom ℚ
  let G := Tᵀ * T
  have mapG : G.map f = (T.map f)ᵀ * T.map f := by unfold G; rw [Matrix.map_mul]; rfl
  have sys : G.map f *ᵥ x = f ∘ (Tᵀ *ᵥ c) := by
    change T.map f *ᵥ x = f ∘ c at sol
    rw [mapG,← Matrix.mulVec_mulVec,sol]
    funext j
    exact (f.map_mulVec Tᵀ c j).symm
  have adj : G.adjugate.map f = (G.map f).adjugate := f.map_adjugate G
  have eqdet : (G.map f).det = (G.det : ℚ) := (f.map_det G).symm
  rw [Matrix.cramer_eq_adjugate_mulVec]
  change f ((G.adjugate *ᵥ (Tᵀ *ᵥ c)) j) = (G.det : ℚ) * x j
  rw [f.map_mulVec,adj,← sys,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
    Matrix.smul_mulVec,Matrix.one_mulVec,eqdet]
  rfl

noncomputable def recover (j : K) : ℚ :=
  ((Tᵀ * T).cramer (Tᵀ *ᵥ c) j : ℤ) / ((Tᵀ*T).det : ℚ)

theorem recovery (h : Unique T) {x : K → ℚ} (sol : Solution T c x) : recover T c = x := by
  funext j
  have nz : ((Tᵀ * T).det : ℚ) ≠ 0 := by exact_mod_cast regular T h
  rw [recover,div_eq_iff nz,identity T c sol,mul_comm]

omit [DecidableEq K] [Fintype K] in
theorem inner {M : ℕ} (a : ∀ i j, |T i j| ≤ M) (b : ∀ i, |c i| ≤ M) (j) :
    |(Tᵀ *ᵥ c) j| ≤ ((Fintype.card I * M^2 : ℕ) : ℤ) := by
  change |∑ i, T i j * c i| ≤ _
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _i : I, (M : ℤ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,sq]
      exact mul_le_mul (a i j) (b i) (abs_nonneg _) (by positivity)
    _ = _ := by simp

theorem bounds {M : ℕ} (a : ∀ i j, |T i j| ≤ M) (b : ∀ i, |c i| ≤ M) :
    let d := limit (Fintype.card I) (Fintype.card K) M
    |(Tᵀ*T).det| ≤ (d:ℤ) ∧ ∀ j, |(Tᵀ*T).cramer (Tᵀ *ᵥ c) j| ≤ (d:ℤ) := by
  let N := Fintype.card I * M^2
  have g (i j) : |(Tᵀ*T) i j| ≤ (N:ℤ) :=
    inner T (fun k => T k j) a (fun k => a k j) i
  have bound (A : Matrix K K ℤ) (ok : ∀ i j, |A i j| ≤ N) :
      |A.det| ≤ (limit (Fintype.card I) (Fintype.card K) M : ℤ) := by
    simpa only [limit,N,Nat.cast_mul,Nat.cast_pow] using det_le A N ok
  refine ⟨bound _ g,?_⟩
  intro j
  rw [Matrix.cramer_apply]
  apply bound
  intro u v
  by_cases eq : v = j
  · subst v
    rw [Matrix.updateCol_self]
    exact inner T c a b u
  · rw [Matrix.updateCol_ne eq]
    exact g u v

end Polylog.Exact.Gram

namespace Polylog.Exact.Gram
open Matrix Finset
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]
    (T : Matrix I K ℤ) (c : I → ℤ)

def cost (w : K → ℤ) (x : K → ℚ) := ∑ j, (w j:ℚ)*x j

theorem scalar_bound {n d : ℤ} {D B : ℕ} {u : ℚ} (nz : d ≠ 0)
    (den : |d| ≤ (D:ℤ)) (num : |n| ≤ (B:ℤ)) (eq : (n:ℚ) = d*u) :
    u.den ≤ D ∧ u ≤ (B:ℚ) := by
  have pos : (1:ℚ) ≤ |(d:ℚ)| := by exact_mod_cast Int.one_le_abs nz
  have repr : u = Rat.divInt n d := by
    rw [Rat.divInt_eq_div,eq_div_iff (by exact_mod_cast nz),eq,mul_comm]
  have dvd : u.den ∣ d.natAbs := by
    rw [repr,← Int.natCast_dvd_natCast,Int.dvd_natAbs]
    exact Rat.den_dvd _ _
  have bound : d.natAbs ≤ D := by
    rw [← Int.natCast_natAbs] at den
    exact_mod_cast den
  refine ⟨(Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd).trans bound,?_⟩
  calc
    u ≤ |u| := le_abs_self _
    _ ≤ |(d:ℚ)| * |u| := le_mul_of_one_le_left (abs_nonneg _) pos
    _ = |(n:ℚ)| := by rw [← abs_mul,← eq]
    _ ≤ B := by exact_mod_cast num

def priceLimit (m n M : ℕ) := n * (M * limit m n M)

theorem cost_bound {M : ℕ} (a : ∀ i j, |T i j| ≤ M) (b : ∀ i, |c i| ≤ M)
    (w : K → ℤ) (small : ∀ j, |w j| ≤ M) (h : Unique T)
    {x : K → ℚ} (sol : Solution T c x) :
    let m := Fintype.card I
    let n := Fintype.card K
    (cost w x).den ≤ limit m n M ∧ cost w x ≤ (priceLimit m n M : ℚ) := by
  let d := limit (Fintype.card I) (Fintype.card K) M
  let y := (Tᵀ*T).cramer (Tᵀ *ᵥ c)
  obtain ⟨den,cap⟩ := bounds T c a b
  apply scalar_bound (n := ∑ i, w i * y i) (regular T h) den
  · apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _i : K, (M:ℤ)*(d:ℤ) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (small j) (cap j) (abs_nonneg _) (by positivity)
      _ = _ := by simp [priceLimit,d]
  · unfold cost
    rw [Int.cast_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have eq : (y j:ℚ) = ((Tᵀ*T).det : ℚ)*x j := identity T c sol j
    rw [Int.cast_mul,eq,mul_left_comm]

end Polylog.Exact.Gram
