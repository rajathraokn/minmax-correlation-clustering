import CorrelationClustering.AstraRatioPrice

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def count (K Z : ℕ) :=
  let a := mul Z.size Z 3 4
  let k := K.size
  let w := a.1.size
  if emptyFuel k K then (0,a.2+Z.size+2*k+1)
  else
    let t := divide k K w a.1
    (t.1,a.2+Z.size+2*k+1+w+t.2.2)

theorem count_value (K Z : ℕ) :
    ⌊(1 / (K : ℚ)) / (32 * (1 / (128 * (Z : ℚ))))⌋₊ = 4*Z/K := by
  have eq : (1 / (K : ℚ)) / (32 * (1 / (128 * (Z : ℚ)))) = ((4*Z : ℕ) : ℚ)/K := by
    push_cast
    rw [div_eq_mul_inv (1 / (K : ℚ)),mul_inv_rev,one_div,one_div,inv_inv]
    ring
  rw [eq,Nat.floor_div_eq_div]

def countFee (h : ℕ) := 3*(3+h+1)+h+2*h+1+4*h+4*h*(2*(h+1)+2)

theorem count_spec (K Z : ℕ) :
    (count K Z).1 = 4*Z/K ∧ (count K Z).2 ≤ countFee (K+Z) := by
  have k : K < 2^K.size := Nat.size_le.mp le_rfl
  have z : Z < 2^Z.size := Nat.size_le.mp le_rfl
  obtain ⟨eq,le⟩ := mul_spec _ _ z 3 4 (by decide)
  have a : K.size ≤ K := Nat.size_le.mpr Nat.lt_two_pow_self
  have b : Z.size ≤ Z := Nat.size_le.mpr Nat.lt_two_pow_self
  have c : (4*Z).size ≤ 4*Z := Nat.size_le.mpr Nat.lt_two_pow_self
  by_cases e : K = 0
  · subst K
    simp only [count,emptyFuel_spec k,decide_true,if_true,Nat.div_zero,countFee]
    exact ⟨trivial,by nlinarith⟩
  · have step := divide_spec _ _ k (Nat.pos_of_ne_zero e) (4*Z).size (4*Z) (Nat.size_le.mp le_rfl)
    simp only [count,eq,step,emptyFuel_spec k,e,decide_false,Bool.false_eq_true,if_false,countFee]
    exact ⟨trivial,Nat.add_le_add (by omega) (by gcongr <;> omega)⟩

#print axioms count_value
#print axioms count_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
