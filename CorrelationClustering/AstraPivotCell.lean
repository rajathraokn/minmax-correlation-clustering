import CorrelationClustering.AstraFieldCost
import CorrelationClustering.AstraPivotLoop

namespace CorrelationClustering.Astra
open LP.Elim

theorem Width.inv {b : ℕ} {x : ℚ} (h : Width b x) (nz : x ≠ 0) : Width b x⁻¹ := by
  have n : x.num ≠ 0 := by intro e; exact nz (Rat.zero_of_num_zero e)
  have dn : (x.num : ℚ) ≠ 0 := by exact_mod_cast n
  have eq : x⁻¹ * (x.num : ℚ) = (x.den : ℚ) := by
    rw [Rat.inv_def',Rat.divInt_eq_div,Int.cast_natCast,div_mul_cancel₀ _ dn]
  exact quotient_width (D := 1) (by decide)
    ⟨x.den,by simpa using h.2,by simp⟩ ⟨x.num,h.1,by simp⟩ dn eq

namespace Exec.Bits
variable {κ : Type*} [DecidableEq κ]

/-- In a nonpivot row the stored matrix uses the Schur complement.
Evaluate it directly to avoid forming a normalized row twice. -/
def pivotCell (b : ℕ) (A : κ → κ → Fraction) (i j k : κ) : Output :=
  if j = i then ((if i = k then 1 else 0,1),0) else
  let q := ratio (b+1) (A j i) (A i i)
  let t := times (2*b+1) q.1 (A i k)
  let z := minus (3*b+1) (A j k) t.1
  (z.1,q.2+t.2+z.2)

theorem scalar_mono {a b : ℕ} (h : a ≤ b) : scalarFee a ≤ scalarFee b := by
  unfold scalarFee
  gcongr

theorem pivotCell_spec (b : ℕ) (A : Mat κ) (i j k : κ)
    (small : ∀ u v, Width b (A u v)) (nz : A i i ≠ 0) :
    let out := pivotCell b (fun u v => word (A u v)) i j k
    out.1 = word (LP.Elim.sweep A i j k) ∧ out.2 ≤ 3 * scalarFee (3*b) := by
  rw [LP.Elim.sweep_apply A i nz]
  by_cases e : j = i
  · by_cases d : i = k <;> simp [e,d,pivotCell,Matrix.one_apply,word]
  have q : Width (2*b) (A j i / A i i) := by
    rw [div_eq_mul_inv]
    exact ((small j i).mul ((small i i).inv nz)).mono (by omega)
  have a := (small i k).mono (by omega : b ≤ 2*b)
  have t := (q.mul (small i k)).mono (by omega : 2*b + b ≤ 3*b)
  have z := (small j k).mono (by omega : b ≤ 3*b)
  have val : clearCol A i j k = A j k - A j i / A i i * A i k := by
    simp [clearCol,weights,Matrix.one_apply,e,sub_eq_add_neg,neg_div]
  simp only [pivotCell,if_neg e,val,(ratio_spec (small j i) (small i i)).1,
    (times_spec q a).1,(minus_spec z t).1]
  have c1 := (scalar_cost (small j i) (small i i)).2.1.trans
    (scalar_mono (by omega : b ≤ 3*b))
  have c2 := (scalar_cost q a).1.trans (scalar_mono (by omega : 2*b ≤ 3*b))
  have c3 := (scalar_cost z t).2.2.2.1
  exact ⟨trivial,(Nat.add_le_add (Nat.add_le_add c1 c2) c3).trans (by omega)⟩

#print axioms pivotCell_spec
#guard (pivotCell 4 (fun i j : Fin 2 => word ((!![2,3; 1,4] : Mat (Fin 2)) i j))
  0 1 1).1 == (5,2)
end Exec.Bits
end CorrelationClustering.Astra
