import CorrelationClustering.AstraCutScale

namespace CorrelationClustering.Astra.LP.Cut
open Matrix
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

abbrev Vec (κ : Type*) := κ → ℚ
abbrev Mat (κ : Type*) := Matrix κ κ ℚ

def energy (P : Mat κ) (x : Vec κ) := x ⬝ᵥ (P *ᵥ x)

structure Valid (P : Mat κ) : Prop where
  symm : Pᵀ = P
  pos : ∀ x : Vec κ, x ≠ 0 → 0 < energy P x
  det : 0 < P.det

theorem Valid.nonneg {P : Mat κ} (ok : Valid P) (x : Vec κ) : 0 ≤ energy P x := by
  by_cases e : x = 0
  · simp [e,energy]
  exact (ok.pos x e).le

omit [DecidableEq κ] in
theorem shift {P : Mat κ} (symm : Pᵀ = P) (x v a : Vec κ) (t : ℚ) (eq : P *ᵥ v = a) :
    energy P (x - t • v) = energy P x - 2*t*(a ⬝ᵥ x) + t^2*(a ⬝ᵥ v) := by
  have swap : v ⬝ᵥ (P *ᵥ x) = a ⬝ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,symm,eq]
  simp only [energy,mulVec_sub,mulVec_smul,eq,sub_dotProduct,dotProduct_sub,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,swap,dotProduct_comm x a,dotProduct_comm v a]
  ring

def rankOne (a b : Vec κ) : Mat κ := Matrix.of fun i j => a i * b j

omit [DecidableEq κ] in
theorem rank_mul (a b x : Vec κ) :
    rankOne a b *ᵥ x = (b ⬝ᵥ x) • a := by
  funext i
  simp only [rankOne,mulVec,of_apply,dotProduct,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm _ (a i),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem det_update (P : Mat κ) (v a : Vec κ) (t : ℚ) (eq : P *ᵥ v = a) :
    (P + t • rankOne a a).det = P.det * (1+t*(a ⬝ᵥ v)) := by
  have outer (b : Vec κ) : replicateCol Unit b * replicateRow Unit a = rankOne b a := by
    ext i j
    simp [Matrix.mul_apply,rankOne]
  have e : P + t • rankOne a a =
      P * (1 + replicateCol Unit (t • v) * replicateRow Unit a) := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← replicateCol_mulVec,
        mulVec_smul,eq,outer]
    congr 1
    ext i j
    simp [rankOne,mul_assoc]
  rw [e,det_mul,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul]

def narrow (P : Mat κ) (a : Vec κ) (t : ℚ) :=
  (1-2*t^2) • (P + t • rankOne a a)

omit [DecidableEq κ] in
theorem narrow_energy (P : Mat κ) (a x : Vec κ) (t : ℚ) :
    energy (narrow P a t) x = (1-2*t^2) * (energy P x + t*(a ⬝ᵥ x)^2) := by
  simp only [energy,narrow,smul_mulVec_assoc,add_mulVec,rank_mul,dotProduct_smul,
    dotProduct_add,smul_eq_mul,dotProduct_comm x a]
  ring

theorem narrow_spec (P : Mat κ) (v a : Vec κ) (ok : Valid P) (eq : P *ᵥ v = a)
    (lo : 1/16 ≤ a ⬝ᵥ v) (hi : a ⬝ᵥ v ≤ 1) :
    let t := step (Fintype.card κ)
    let Q := narrow P a t
    Valid Q ∧ P.det * (1+t/32) ≤ Q.det ∧
    ∀ x : Vec κ, energy P x ≤ 1 → 0 ≤ a ⬝ᵥ x → energy Q (x - t • v) ≤ 1 := by
  let t := step (Fintype.card κ)
  have ht : 0 < t := (step_bounds _).1
  have small : t ≤ 1/128 := (step_bounds _).2.1
  have growth : P.det * (1+t/32) ≤ (narrow P a t).det := by
    rw [narrow,det_smul,det_update _ v _ _ eq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (gain _ _ lo) ok.det.le
  refine ⟨⟨?_,?_,?_⟩,growth,?_⟩
  · have sym : (rankOne a a)ᵀ = rankOne a a := by ext; simp [rankOne,mul_comm]
    simp only [narrow,transpose_smul,transpose_add,ok.symm,sym]
  · intro x hx
    rw [narrow_energy]
    have h := ok.pos x hx
    exact mul_pos (by change 0 < 1-2*t^2; nlinarith) (add_pos_of_pos_of_nonneg h
      (mul_nonneg ht.le (sq_nonneg _)))
  · exact lt_of_lt_of_le (mul_pos ok.det (by positivity)) growth
  · intro x hx cut
    have hw : a ⬝ᵥ x ≤ 1 := by
      have aux := ok.nonneg (x - (1:ℚ) • v)
      rw [shift ok.symm x v a 1 eq] at aux
      linarith
    rw [narrow_energy,shift ok.symm x v a _ eq,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact cut_scalar _ _ _ _ hx cut hw (by linarith) hi ht small

structure State (κ : Type*) where
  P : Mat κ
  c : Vec κ

def State.inside (S : State κ) (x : Vec κ) := energy S.P (x-S.c) ≤ 1

/-- Solve P v = a using exact rationals. A polynomial implementation of
the determinant and adjugate remains a separate obligation. -/
def direction (P : Mat κ) (a : Vec κ) :=
  P.det⁻¹ • (P.adjugate *ᵥ a)

theorem direction_eq (P : Mat κ) (a : Vec κ) (ok : Valid P) :
    P *ᵥ direction P a = a := by
  rw [direction,mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec_assoc,
    one_mulVec,smul_smul,inv_mul_cancel₀ ok.det.ne',one_smul]

def advance (S : State κ) (a : Vec κ) : State κ :=
  let v := direction S.P a
  let f := factor (a ⬝ᵥ v)
  let t := step (Fintype.card κ)
  ⟨narrow S.P (f • a) t, S.c + t • (f • v)⟩

theorem advance_spec (S : State κ) (a : Vec κ) (ok : Valid S.P) (ne : a ≠ 0) :
    let Q := advance S a
    Valid Q.P ∧ S.P.det * (1+step (Fintype.card κ)/32) ≤ Q.P.det ∧
    ∀ x, S.inside x → 0 ≤ a ⬝ᵥ (x-S.c) → Q.inside x := by
  let v := direction S.P a
  have eq : S.P *ᵥ v = a := direction_eq _ _ ok
  have nz : v ≠ 0 := by intro e; exact ne (by rw [← eq,e,mulVec_zero])
  have pos : 0 < a ⬝ᵥ v := by
    have h := ok.pos v nz
    rwa [energy,eq,dotProduct_comm] at h
  let f := factor (a ⬝ᵥ v)
  have norm : 1/16 ≤ (f • a) ⬝ᵥ (f • v) ∧ (f • a) ⬝ᵥ (f • v) ≤ 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    exact normalized _ pos
  obtain ⟨good,grow,keep⟩ := narrow_spec S.P (f • v) (f • a) ok
    (by rw [mulVec_smul,eq]) norm.1 norm.2
  refine ⟨good,grow,fun x hx cut => ?_⟩
  change energy _ (x - (S.c + _)) ≤ 1
  rw [← sub_sub]
  exact keep _ hx (by rw [smul_dotProduct,smul_eq_mul]; exact mul_nonneg (factor_pos _).le cut)

#print axioms advance_spec
end CorrelationClustering.Astra.LP.Cut
