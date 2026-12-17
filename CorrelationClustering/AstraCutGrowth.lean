import CorrelationClustering.AstraCutSolver

namespace CorrelationClustering.Astra.LP.Cut
open Matrix
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Every cut controls the entire quadratic form, even when the LP
has no feasible point. This does not rely on the inner box promise. -/
theorem one_growth (S : State κ) (a : Vec κ) (ok : Valid S.P) (ne : a ≠ 0) (x : Vec κ) :
    energy S.P x ≤ 2 * energy (advance S a).P x ∧
    energy (advance S a).P x ≤ 2 * energy S.P x := by
  let v := direction S.P a
  let f := factor (a ⬝ᵥ v)
  let t := step (Fintype.card κ)
  have eq : S.P *ᵥ v = a := direction_eq _ _ ok
  have nz : v ≠ 0 := by intro e; exact ne (by rw [← eq,e,mulVec_zero])
  have pos : 0 < a ⬝ᵥ v := by
    have h := ok.pos v nz
    rwa [energy,eq,dotProduct_comm] at h
  have norm : (f • a) ⬝ᵥ (f • v) ≤ 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
    exact (normalized _ pos).2
  let w := (f • a) ⬝ᵥ x
  have le : w^2 ≤ energy S.P x := by
    have h := ok.nonneg (x-w • (f • v))
    rw [shift ok.symm x (f • v) (f • a) w (by rw [mulVec_smul,eq])] at h
    change 0 ≤ energy S.P x - 2*w*w + w^2*((f • a) ⬝ᵥ (f • v)) at h
    nlinarith only [h,mul_le_mul_of_nonneg_left norm (sq_nonneg w)]
  have ht : 0 < t := (step_bounds _).1
  have h1 : t ≤ 1/128 := (step_bounds _).2.1
  have upper : t*w^2 ≤ energy S.P x :=
    (mul_le_of_le_one_left (sq_nonneg w) (by linarith)).trans le
  have nonneg := ok.nonneg x
  have h0 : 0 ≤ t*w^2 := mul_nonneg ht.le (sq_nonneg w)
  change energy S.P x ≤ 2 * energy (narrow S.P (f • a) t) x ∧
    energy (narrow S.P (f • a) t) x ≤ 2 * energy S.P x
  rw [narrow_energy]
  constructor
  · have aux : 1/2 ≤ 1-2*t^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right aux (add_nonneg nonneg h0)]
  · exact (mul_le_of_le_one_left (add_nonneg nonneg h0)
      (by nlinarith [sq_nonneg t])).trans (by linarith)


def Controlled (i : ℕ) (S : State κ) :=
  Valid S.P ∧ ∀ x : Vec κ,
    x ⬝ᵥ x ≤ (limit (Fintype.card κ) : ℚ)*2^i*energy S.P x ∧
    energy S.P x ≤ 2^i*(x ⬝ᵥ x)

theorem control_start (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Controlled 0 (start κ) := by
  refine ⟨(initial κ).1,fun x => ?_⟩
  let L : ℚ := limit (Fintype.card κ)
  have pos : 0 < L := limit_pos _
  have one : 1 ≤ L := by unfold L limit; push_cast; linarith [Nat.cast_nonneg (α := ℚ) (Fintype.card κ)]
  have nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun j _ => mul_self_nonneg (x j)
  simp only [start,energy,smul_mulVec_assoc,one_mulVec,dotProduct_smul,
    smul_eq_mul,pow_zero,mul_one,one_mul]
  exact ⟨(mul_inv_cancel_left₀ pos.ne' _).ge,
    mul_le_of_le_one_left nn (inv_le_one_of_one_le₀ one)⟩

theorem control_next {i : ℕ} {S : State κ} (h : Controlled i S) {a : Vec κ} (ne : a ≠ 0) :
    Controlled (i+1) (advance S a) := by
  refine ⟨(advance_spec S a h.1 ne).1,fun x => ?_⟩
  obtain ⟨lo,hi⟩ := one_growth S a h.1 ne x
  constructor
  · apply (h.2 x).1.trans
    have le := mul_le_mul_of_nonneg_left lo
      (mul_nonneg (limit_pos (Fintype.card κ)).le (show 0 ≤ (2:ℚ)^i by positivity))
    rw [pow_succ]
    exact le.trans (le_of_eq (by ring))
  · rw [pow_succ',mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left (h.2 x).2 (by norm_num))

theorem controlled_entries {i : ℕ} {S : State κ} (h : Controlled i S) (j k : κ) :
    |S.P j k| ≤ (2:ℚ)^i := by
  let u : Vec κ := Pi.single j 1
  let v : Vec κ := Pi.single k 1
  have ei : energy S.P u ≤ 2^i := by simpa [u] using (h.2 u).2
  have ej : energy S.P v ≤ 2^i := by simpa [v] using (h.2 v).2
  have cross : (S.P *ᵥ v) ⬝ᵥ u = S.P j k := by
    rw [dotProduct_comm]
    simp [u,v]
  have hi := h.1.nonneg (u - (1:ℚ) • v)
  have lo := h.1.nonneg (u - (-1:ℚ) • v)
  rw [shift h.1.symm u v _ _ rfl,cross,dotProduct_comm _ v] at hi lo
  change v ⬝ᵥ (S.P *ᵥ v) ≤ _ at ej
  exact abs_le.mpr ⟨by linarith,by linarith⟩


/-- For q positive, any upper bound on the reciprocal of the scale
also bounds its power-of-two denominator. -/
theorem factor_grid (q : ℚ) (k : ℕ) (large : 1 ≤ factor q * 2^k) :
    ∃ z : ℕ, factor q * 2^k = z := by
  let a := Nat.log 4 q.den
  let b := Nat.log 4 q.num.natAbs + 1
  have eq : factor q * 2^k = (2:ℚ)^(a+k) / 2^b := by
    unfold factor a b
    rw [div_mul_eq_mul_div,← pow_add]
  rw [eq,le_div_iff₀ (by positivity),one_mul] at large
  have le : b ≤ a+k := by
    exact le_of_not_gt fun hlt => not_le_of_gt (pow_lt_pow_right₀ (show (1:ℚ) < 2 by norm_num) hlt) large
  refine ⟨2^(a+k-b),?_⟩
  rw [eq,div_eq_iff (by positivity)]
  push_cast
  rw [← pow_add,Nat.sub_add_cancel le]

def scaleBits (n M i : ℕ) := 4+n+M+limit n+i

/-- A common power-of-two denominator for the direction scale at depth i,
regardless of the row chosen or feasibility. -/
theorem scale_grid {S : State κ} {i M : ℕ} (h : Controlled i S)
    (a : κ → ℤ) (small : ∀ j, |a j| ≤ M)
    (ne : (fun j => (a j : ℚ)) ≠ 0) :
    let b := fun j => (a j : ℚ)
    let f := factor (b ⬝ᵥ direction S.P b)
    ∃ z : ℕ, f * 2^scaleBits (Fintype.card κ) M i = z := by
  let b := fun j => (a j : ℚ)
  let v := direction S.P b
  let f := factor (b ⬝ᵥ v)
  let w := f • v
  let n := Fintype.card κ
  let L := (limit n : ℚ) * 2^i
  have eq : S.P *ᵥ v = b := direction_eq _ _ h.1
  have nz : v ≠ 0 := by intro e; exact ne (by change b = 0; rw [← eq,e,mulVec_zero])
  have pos : 0 < b ⬝ᵥ v := by
    have aux := h.1.pos v nz
    rwa [energy,eq,dotProduct_comm] at aux
  have norm : 1/16 ≤ energy S.P w ∧ energy S.P w ≤ 1 := by
    simp only [energy,w,mulVec_smul,eq,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      dotProduct_comm v b,← mul_assoc,← sq]
    exact normalized _ pos
  have big : 1 ≤ L := by
    have base : (1:ℚ) ≤ limit n := by unfold limit; push_cast; linarith [Nat.cast_nonneg (α := ℚ) n]
    exact base.trans (le_mul_of_one_le_right (limit_pos n).le (one_le_pow₀ (by norm_num)))
  have normw : w ⬝ᵥ w ≤ L := (h.2 w).1.trans (mul_le_of_le_one_right
    (show 0 ≤ L by linarith) norm.2)
  have size (j : κ) : |w j| ≤ L := by
    have bound : w j * w j ≤ L := le_trans
      (Finset.single_le_sum (f := fun k => w k*w k) (fun k _ => mul_self_nonneg _)
        (Finset.mem_univ j)) normw
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have lo : 1/16 ≤ f * (n * (M:ℚ) * L) := by
    have e : energy S.P w = f * (b ⬝ᵥ w) := by
      unfold energy
      rw [show S.P *ᵥ w = f • b by rw [show w = f • v by rfl,mulVec_smul,eq],
        dotProduct_smul,dotProduct_comm,smul_eq_mul]
    refine norm.1.trans ?_
    rw [e]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (sum_bound a w M L small size))
      (factor_pos _).le
  have pow (r : ℕ) : (r:ℚ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have high : (n:ℚ)*M*L ≤ 2^(n+M+limit n+i) := by
    simp only [pow_add]
    unfold L
    rw [mul_assoc ((2:ℚ)^n * _)]
    exact mul_le_mul (mul_le_mul (pow n) (pow M) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_right (pow (limit n)) (by positivity)) (by positivity) (by positivity)
  apply factor_grid
  change 1 ≤ f * 2^(4+n+M+limit n+i)
  rw [show 4+n+M+limit n+i = 4+(n+M+limit n+i) by omega,pow_add]
  have hf : 0 < f := factor_pos _
  linarith [mul_le_mul_of_nonneg_left high hf.le]

#print axioms controlled_entries
#print axioms scale_grid


def updatedDen (D n k : ℕ) := D * (2^k)^2 * (128*(n+1))^3

theorem clear_update {D n k z : ℕ} (p f : ℚ) (u a b : ℤ)
    (hp : p*D = u) (hf : f * 2^k = z) :
    ∃ w : ℤ, (1-2*(step n)^2) * (p + step n * ((f*a)*(f*b))) * updatedDen D n k = w := by
  let d := 128*(n+1)
  have pd : 0 < (d:ℚ) := by unfold d; positivity
  have t : step n = 1/(d:ℚ) := by simp [step,d]
  refine ⟨((d:ℤ)^2-2) * (u*(2^k)^2*d + (z:ℤ)^2*a*b*D),?_⟩
  rw [t,updatedDen]
  change _ * ((D * (2^k)^2 * d^3 : ℕ) : ℚ) = _
  push_cast
  rw [← hp,← hf]
  field_simp
  ring

def GridAt (P : Mat κ) (D : ℕ) := ∀ j k, ∃ z : ℤ, P j k * D = z

theorem grid_start (κ : Type*) [Fintype κ] [DecidableEq κ] :
    GridAt (start κ).P (limit (Fintype.card κ)) := by
  intro j k
  refine ⟨if j = k then 1 else 0,?_⟩
  have pos := limit_pos (Fintype.card κ)
  by_cases e : j = k <;> simp [start,Matrix.one_apply,e,pos.ne']
  exact inv_mul_cancel₀ pos.ne'

theorem grid_next {S : State κ} {i M D : ℕ} (h : Controlled i S) (grid : GridAt S.P D)
    (a : κ → ℤ) (small : ∀ j, |a j| ≤ M) (ne : (fun j => (a j : ℚ)) ≠ 0) :
    GridAt (advance S (fun j => (a j : ℚ))).P
      (updatedDen D (Fintype.card κ) (scaleBits (Fintype.card κ) M i)) := by
  obtain ⟨z,hz⟩ := scale_grid h a small ne
  intro j k
  obtain ⟨u,hu⟩ := grid j k
  exact clear_update (n := Fintype.card κ) _ _ u (a j) (a k) hu hz

#print axioms grid_start
#print axioms grid_next


def commonDen (n M : ℕ) : ℕ → ℕ
  | 0 => limit n
  | i+1 => updatedDen (commonDen n M i) n (scaleBits n M i)

theorem commonDen_pos (n M i : ℕ) : 0 < commonDen n M i := by
  induction i with
  | zero => unfold commonDen limit; positivity
  | succ i ih => rw [commonDen,updatedDen]; positivity

def matrixBits (n M i : ℕ) :=
  limit n + i * (scaleBits n M i * 2 + 128*(n+1)*3)

theorem commonDen_bits (n M i : ℕ) : commonDen n M i ≤ 2^matrixBits n M i := by
  induction i with
  | zero => simpa [commonDen,matrixBits] using (Nat.lt_two_pow_self (n := limit n)).le
  | succ i ih =>
    have le := Nat.mul_le_mul (Nat.mul_le_mul_right ((2^scaleBits n M i)^2) ih)
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := 128*(n+1))).le 3)
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add] at le
    rw [commonDen,updatedDen,← pow_mul]
    refine le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
    unfold matrixBits scaleBits
    nlinarith

/-- Each nonterminal transition of the loop applies a nonzero row.
This relation allows any order of such cuts, including on infeasible inputs. -/
inductive Path (M : ℕ) : ℕ → State κ → Prop
  | init : Path M 0 (start κ)
  | next {i S} (prev : Path M i S) (a : κ → ℤ)
      (small : ∀ j, |a j| ≤ M) (ne : (fun j => (a j : ℚ)) ≠ 0) :
      Path M (i+1) (advance S (fun j => (a j : ℚ)))

theorem path_grid {M i : ℕ} {S : State κ} (h : Path M i S) :
    Controlled i S ∧ GridAt S.P (commonDen (Fintype.card κ) M i) := by
  induction h with
  | init => exact ⟨control_start κ,grid_start κ⟩
  | next _ a small ne ih =>
    exact ⟨control_next ih.1 ne,grid_next ih.1 ih.2 a small ne⟩

#print axioms commonDen_pos
#print axioms commonDen_bits
#print axioms path_grid

end CorrelationClustering.Astra.LP.Cut
