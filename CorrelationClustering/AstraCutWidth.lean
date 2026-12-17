import CorrelationClustering.AstraPivotWidth
import CorrelationClustering.AstraPivot

namespace CorrelationClustering.Astra
open LP LP.Elim
variable {x y : ℚ} {a b : ℕ}

theorem Width.of_cell {D : ℕ} (h : Cell D b x) (pos : 0 < D) (le : D ≤ 2^b) :
    Width b x :=
  quotient_width pos h (show Cell D b 1 from ⟨D,by simpa using le,by simp⟩)
    one_ne_zero (mul_one x)

theorem Width.cell (h : Width b x) : Cell x.den b x :=
  ⟨x.num,h.1,(eq_div_iff (by exact_mod_cast x.den_ne_zero : (x.den : ℚ) ≠ 0)).mp
    (Rat.num_div_den x).symm⟩

theorem Width.mul (hx : Width a x) (hy : Width b y) : Width (a+b) (x*y) := by
  obtain ⟨u,hu,ex⟩ := hx.cell
  obtain ⟨v,hv,ey⟩ := hy.cell
  refine Width.of_cell (D := x.den*y.den) ⟨u*v,?_,?_⟩
    (Nat.mul_pos x.den_pos y.den_pos) ?_
  · rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul hu hv
  · rw [Nat.cast_mul,Int.cast_mul,← ex,← ey]; ring
  · rw [pow_add]; exact Nat.mul_le_mul hx.2 hy.2

theorem Width.add (hx : Width a x) (hy : Width b y) : Width (a+b+1) (x+y) := by
  obtain ⟨u,hu,ex⟩ := hx.cell
  obtain ⟨v,hv,ey⟩ := hy.cell
  refine Width.of_cell (D := x.den*y.den) ⟨u*y.den+x.den*v,?_,?_⟩
    (Nat.mul_pos x.den_pos y.den_pos) ?_
  · apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      pow_succ,pow_add,mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul hu hy.2) (Nat.mul_le_mul hx.2 hv)
  · push_cast
    rw [← ex,← ey]; ring
  · apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ (a+b)))
    rw [pow_add]; exact Nat.mul_le_mul hx.2 hy.2

theorem Width.int {z : ℤ} (h : |z| ≤ (b : ℤ)) : Width b (z : ℚ) := by
  rw [← Int.natCast_natAbs] at h
  have le : z.natAbs ≤ b := by exact_mod_cast h
  exact ⟨le.trans Nat.lt_two_pow_self.le,Nat.one_le_pow _ _ (by decide)⟩

theorem Width.sum {κ : Type*} [DecidableEq κ] (s : Finset κ) (f : κ → ℚ)
    (h : ∀ j, Width b (f j)) : Width (s.card*(b+1)) (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp [Width]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.succ_mul]
    exact ((h j).add ih).mono (by omega)

theorem Width.scale (h : Width b x) : Width (b+1) (Cut.factor x) := by
  have log (m : ℕ) (hm : m ≤ 2^b) : Nat.log 4 m ≤ b :=
    (Nat.log_monotone (b := 4) (hm.trans (Nat.pow_le_pow_left (by decide) b))).trans
      (Nat.log_pow (by decide : 1 < 4) b).le
  let k := Nat.log 4 x.num.natAbs+1
  refine Width.of_cell (D := 2^k) ⟨((2:ℕ)^Nat.log 4 x.den : ℕ),?_,?_⟩ (by positivity)
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (log _ h.1)))
  · rw [Int.natAbs_natCast]
    exact Nat.pow_le_pow_right (by decide) ((log _ h.2).trans (Nat.le_succ _))
  · unfold Cut.factor k
    push_cast
    rw [div_mul_cancel₀ _ (by positivity)]

theorem Width.step (p : ℕ) : Width (128*(p+1)) (Cut.step p) := by
  refine Width.of_cell (D := 128*(p+1)) ⟨1,?_,?_⟩ (by positivity) Nat.lt_two_pow_self.le
  · exact Nat.one_le_pow _ _ (by decide)
  · unfold Cut.step
    push_cast
    rw [div_mul_cancel₀ _ (by positivity)]

#print axioms Width.add
#print axioms Width.mul
#print axioms Width.scale
end CorrelationClustering.Astra

namespace CorrelationClustering.Astra.LP.Cut
open Matrix Elim
variable {κ : Type*} [DecidableEq κ] [Fintype κ] {M i : ℕ} {S : State κ}

def inputBits (p M i : ℕ) := i + M + matrixBits p M i
def dirBits (p M i : ℕ) := detBits p (inputBits p M i)
def dotBits (p M i : ℕ) := p * (M + dirBits p M i + 1)
def increment (p M i : ℕ) := 128*(p+1) + (dotBits p M i + 1 + dirBits p M i) + 1
def centerBits (p M i : ℕ) := i * increment p M i

theorem input_den (p M i : ℕ) : commonDen p M i ≤ 2^inputBits p M i :=
  (commonDen_bits p M i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

theorem Path.cells (path : Path M i S) (j k : κ) :
    Cell (commonDen (Fintype.card κ) M i) (inputBits (Fintype.card κ) M i) (S.P j k) := by
  obtain ⟨h,grid⟩ := path_grid path
  obtain ⟨z,hz⟩ := grid j k
  refine ⟨z,?_,hz⟩
  let p := Fintype.card κ
  have cap : |(z : ℚ)| ≤ 2^i * (commonDen p M i : ℚ) := by
    rw [← hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (commonDen p M i))]
    exact mul_le_mul_of_nonneg_right (controlled_entries h j k) (by positivity)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at cap
  have zz : z.natAbs ≤ 2^i * commonDen p M i := by exact_mod_cast cap
  rw [inputBits,pow_add]
  exact zz.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (commonDen_bits _ _ _))

theorem Path.column (path : Path M i S) (a : κ → ℤ) (small : ∀ j, |a j| ≤ M)
    (j u v : κ) :
    Cell (commonDen (Fintype.card κ) M i) (inputBits (Fintype.card κ) M i)
      (S.P.updateCol j (fun k => (a k : ℚ)) u v) := by
  by_cases e : v = j
  · subst v
    rw [updateCol_self]
    refine ⟨a u * commonDen (Fintype.card κ) M i,?_,by push_cast; rfl⟩
    have le := small u
    rw [← Int.natCast_natAbs] at le
    have bound : (a u).natAbs ≤ M := by exact_mod_cast le
    rw [Int.natAbs_mul,Int.natAbs_natCast,inputBits,pow_add]
    exact Nat.mul_le_mul ((bound.trans Nat.lt_two_pow_self.le).trans
      (Nat.pow_le_pow_right (by decide) (by omega))) (commonDen_bits _ _ _)
  · rw [updateCol_ne e]; exact path.cells _ _

theorem Path.direction_width (path : Path M i S) (a : κ → ℤ) (small : ∀ j, |a j| ≤ M)
    (j : κ) : Width (dirBits (Fintype.card κ) M i)
      (Cut.direction S.P (fun k => (a k : ℚ)) j) := by
  let b := fun k => (a k : ℚ)
  have nz := (path_grid path).1.1.det.ne'
  have eq : Cut.direction S.P b j * S.P.det = (S.P.updateCol j b).det := by
    rw [Cut.direction,Pi.smul_apply,smul_eq_mul,← cramer_eq_adjugate_mulVec,cramer_apply,
      mul_comm _ S.P.det,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
  exact quotient_width (pow_pos (commonDen_pos _ _ _) _) (det_cell _ (path.column a small j))
    (det_cell _ path.cells) nz eq

theorem Path.dot_width (path : Path M i S) (a : κ → ℤ) (small : ∀ j, |a j| ≤ M) :
    let b := fun k => (a k : ℚ)
    Width (dotBits (Fintype.card κ) M i) (b ⬝ᵥ Cut.direction S.P b) := by
  simpa only [dotBits,dotProduct,Finset.card_univ] using
    Width.sum Finset.univ _ (fun j => (Width.int (small j)).mul (path.direction_width a small j))

theorem increment_mono (p M i : ℕ) : increment p M i ≤ increment p M (i+1) := by
  unfold increment dotBits dirBits detBits inputBits matrixBits scaleBits
  gcongr <;> omega

theorem Path.center_width (path : Path M i S) (j : κ) :
    Width (centerBits (Fintype.card κ) M i) (S.c j) := by
  induction path with
  | init => simp [start,centerBits,Width]
  | @next i S prev a small ne ih =>
    let p := Fintype.card κ
    have size := ih.add ((Width.step p).mul
      ((prev.dot_width a small).scale.mul (prev.direction_width a small j)))
    simp only [advance,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply size.mono
    have le := Nat.mul_le_mul_left (i+1) (increment_mono p M i)
    rw [Nat.succ_mul] at le
    exact le_trans (by unfold p centerBits increment; omega) le

#print axioms Path.direction_width
#print axioms Path.center_width
end CorrelationClustering.Astra.LP.Cut
