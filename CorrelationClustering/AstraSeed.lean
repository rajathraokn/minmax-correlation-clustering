import CorrelationClustering.AstraRootRead

namespace CorrelationClustering.Astra.Exec.Bits
open LP Code
variable {κ : Type*} [DecidableEq κ]

def limitCode (p : ℕ) := lit 4 * (lit p + lit 1)

theorem limitCode_eq (p : ℕ) : (limitCode p).run.1 = Cut.limit p := by
  simp [limitCode,run_val,Cut.limit]

/-- The diagonal reciprocal is reduced since its numerator is one. -/
def diagonal (p : ℕ) : ℚ × ℕ :=
  let z := (limitCode p).run
  have pos : z.1 ≠ 0 := by
    change (limitCode p).run.1 ≠ 0
    rw [limitCode_eq,Cut.limit]
    positivity
  (⟨1,z.1,pos,by simp⟩,z.2+z.1.size+1)

theorem diagonal_eq (p : ℕ) : (diagonal p).1 = (Cut.limit p : ℚ)⁻¹ := by
  rw [← Rat.num_div_den (diagonal p).1]
  change ((1 : ℤ) : ℚ)/((limitCode p).run.1 : ℚ) = _
  simp [limitCode_eq]

def seed (κ : Type*) [DecidableEq κ] (p : ℕ) : Cut.State κ :=
  let u := (diagonal p).1
  ⟨Matrix.of fun i j => if i = j then u else 0,fun _ => 0⟩

theorem seed_eq [Fintype κ] {p : ℕ} (size : p = Fintype.card κ) :
    seed κ p = Cut.start κ := by
  subst p
  dsimp only [seed,Cut.start]
  congr 1
  ext i j
  simp [Matrix.one_apply,diagonal_eq,mul_ite]

theorem diagonal_cost (p : ℕ) : (diagonal p).2 ≤ 16*(p+11)^3 := by
  have mass : (limitCode p).mass ≤ p+11 := by
    change 5+(p+1+2+1)+1 ≤ p+11
    omega
  have pay := (Code.run_spec _ mass).2.trans (Nat.mul_le_mul_right _ mass)
  have size := Nat.size_le.mpr (limitCode p).digits
  rw [← run_val] at size
  dsimp only [diagonal]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add pay (size.trans mass)) _)
  unfold Code.fee
  nlinarith [Nat.zero_le (p^3)]

#print axioms seed_eq
#print axioms diagonal_cost
end CorrelationClustering.Astra.Exec.Bits
