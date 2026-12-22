import Polylog.Height
import Polylog.BoxOptimization

/-! Scale each row separately, including its right hand side.
The objective can be scaled independently as well. -/
namespace Polylog.Exact.Clear
open Finset
variable {K : Type} [Fintype K]

def scale (a : K → ℚ) (b : ℚ) := b.den * ∏ j, (a j).den
def integer (D : ℕ) (q : ℚ) := q.num * ((D/q.den : ℕ):ℤ)

theorem positive (a : K → ℚ) (b : ℚ) : 0 < (scale a b : ℚ) := by
  have p : 0 < scale a b := Nat.mul_pos b.den_pos (prod_pos fun j _ => (a j).den_pos)
  exact_mod_cast p

theorem exact_integer {q : ℚ} {D : ℕ} (dv : q.den ∣ D) :
    (integer D q : ℚ) = q*D := by
  have eq : (q.den:ℚ)*(↑(D/q.den : ℕ) : ℚ) = D := by exact_mod_cast Nat.mul_div_cancel' dv
  rw [integer,Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num,mul_assoc,eq]

theorem divides (a : K → ℚ) (b : ℚ) (j : K) : (a j).den ∣ scale a b :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem (fun u => (a u).den) (mem_univ j)) _

theorem eval (a : K → ℚ) (b : ℚ) (x : Point K) :
    Gram.cost (fun j => integer (scale a b) (a j)) x = (∑ j, a j*x j)*scale a b := by
  rw [Gram.cost,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [exact_integer (divides a b j),mul_right_comm]

def digits (n k : ℕ) := k + (k + n*k)

theorem scaled {a : K → ℚ} {b : ℚ} {k : ℕ}
    (ha : ∀ j, Height k (a j)) (hb : Height k b) :
    scale a b ≤ 2^(k + Fintype.card K*k) := by
  rw [scale,pow_add,mul_comm (Fintype.card K),pow_mul]
  refine Nat.mul_le_mul hb.1 ?_
  calc
    _ ≤ ∏ _j : K, 2^k := prod_le_prod fun i _ => (ha i).1
    _ = _ := by simp

theorem magnitude {a : K → ℚ} {b q : ℚ} {k : ℕ}
    (ha : ∀ j, Height k (a j)) (hb : Height k b)
    (hq : Height k q) (dv : q.den ∣ scale a b) :
    |integer (scale a b) q| ≤ ((2^digits (Fintype.card K) k : ℕ):ℤ) := by
  have le : |(integer (scale a b) q:ℚ)| ≤ 2^digits (Fintype.card K) k := by
    rw [exact_integer dv,abs_mul,abs_of_pos (positive a b),digits,pow_add]
    exact mul_le_mul hq.2 (by exact_mod_cast scaled ha hb) (positive a b).le (by positivity)
  exact_mod_cast le

end Polylog.Exact.Clear

namespace Polylog.Exact.Clear
open Faces
variable {I K : Type} [Fintype K] (A : I → K → ℚ) (b : I → ℚ) (w : K → ℚ)

def program : Program I K :=
  ⟨Matrix.of fun i j => integer (scale (A i) (b i)) (A i j),
    fun i => integer (scale (A i) (b i)) (b i), fun j => integer (scale w 0) (w j)⟩

theorem rows (x : Point K) :
    (∀ i, (program A b w).row i x ≤ 0) ↔ (∀ i, ∑ j, A i j*x j ≤ b i) := by
  apply forall_congr'
  intro i
  change Gram.cost (fun j => integer (scale (A i) (b i)) (A i j)) x -
    (integer (scale (A i) (b i)) (b i):ℚ) ≤ 0 ↔ _
  have dv : (b i).den ∣ scale (A i) (b i) := dvd_mul_right _ _
  rw [sub_nonpos,eval,exact_integer dv,mul_le_mul_iff_left₀ (positive (A i) (b i))]

theorem objective (x : Point K) :
    (program A b w).cost x = (∑ j, w j*x j)*scale w 0 := eval w 0 x

variable {A b w}
theorem small {k : ℕ} (ha : ∀ i j, Height k (A i j)) (hb : ∀ i, Height k (b i))
    (hw : ∀ j, Height k (w j)) :
    (program A b w).Small (2^digits (Fintype.card K) k) :=
  ⟨one_le_pow₀ (by decide),fun i j => magnitude (ha i) (hb i) (ha i j) (divides _ _ _),
    fun i => magnitude (ha i) (hb i) (hb i) (dvd_mul_right _ _),
    fun j => magnitude hw (Height.zero _) (hw j) (divides _ _ _)⟩

end Polylog.Exact.Clear
