import CorrelationClustering.AstraChecked

namespace CorrelationClustering.Astra.Exec
open LP

/-- Absorb the fixed base offset and the ceiling in the depth. Using
max n 2 also covers the two degenerate graph sizes. -/
theorem uniform_power (n : ℕ) {ε : ℝ} (he : 0 < ε) {k : ℕ}
    (rate : (k : ℝ) * ε ≤ 70) :
    (n+524288)^k ≤ (max n 2)^⌈1400/ε⌉₊ := by
  have two : 2 ≤ max n 2 := le_max_right _ _
  have base : n+524288 ≤ (max n 2)^20 := by
    have big : 524288 ≤ (max n 2)^19 := Nat.pow_le_pow_left two 19
    rw [pow_succ]
    exact (show n+524288 ≤ 524288 * max n 2 by omega).trans (Nat.mul_le_mul_right _ big)
  refine (Nat.pow_le_pow_left base k).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  have ex : ((20*k : ℕ) : ℝ) ≤ (⌈1400/ε⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ he]
    push_cast
    linarith
  exact_mod_cast ex

/-- Every response at any attempted budget and the measured work over
all budgets fit one exponent. No solver correctness hypothesis is needed
for these estimates. -/
theorem uniform_cost {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (small : ε ≤ 1) (proc : Routine (List.finRange n) ⌈4/ε⌉₊) :
    let r := ⌈4/ε⌉₊
    let cap := (max n 2)^⌈1400/ε⌉₊
    (checked proc G.pos G.neg).2 ≤ cap ∧ numberCap n r ≤ cap ∧
    ∀ p : Packet (List.finRange n) r, (p.2.val.length+1)*(bitBound n r+1) ≤ cap := by
  let r := ⌈4/ε⌉₊
  have depth : (r : ℝ)*ε ≤ 4+ε := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (4:ℝ)/ε))
    have less : (r : ℝ) - 1 < 4/ε := by unfold r; linarith
    linarith [(lt_div_iff₀ he).mp less]
  have work := (checked_spec (by simp) (List.nodup_finRange n) proc G.pos G.neg).2
  rw [List.length_finRange] at work
  refine ⟨work.trans ((checked_power n r).trans (uniform_power n he ?_)),
    (numbers_power n r).trans (uniform_power n he ?_),?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · intro p
    have bits := packet_bits p
    generalize p.2.val.length = l at bits ⊢
    rw [List.length_finRange] at bits
    refine bits.trans (uniform_power n he ?_)
    push_cast
    linarith

#print axioms uniform_cost
end CorrelationClustering.Astra.Exec
