import CorrelationClustering.AstraRetainRun
import CorrelationClustering.AstraWalkRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem retainBudget (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    (retainDriver G r).2 ≤ (binaryWork G r)^2 := by
  apply (retainDriver_spec G r).2.trans
  rw [indexedRun_eq,sq]
  apply Nat.mul_le_mul
  · have seed : flagLayerCap n ≤ seedFee n r := meterSeed (flagMeter n) hn hr
    exact seed.trans (by unfold binaryWork; omega)
  · unfold binaryWork
    omega

#print axioms retainBudget
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Emit from the actual retained root rows after a source-backed recursion. -/
def retainOutput (G : SignedGraph (Fin n)) (r : ℕ) :=
  let d := retainDriver G r
  let a := sourceEmit d.1.val
  (a.1,d.2+a.2)

theorem retainOutput_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    (retainOutput G r).1 = (List.finRange n).map (fun i => some ((indexedRun G r).1 i)) ∧
    (retainOutput G r).1.length = n ∧
    vectorLabels (retainOutput G r).1 = (indexedRun G r).1 := by
  have e : sourceValue (retainDriver G r).1.val = (indexedRun G r).1 := (retainDriver_spec G r).1
  simp only [retainOutput,sourceEmit_spec,e]
  exact ⟨(emitVector_spec _).1,vectorLabels_emit _⟩

#print axioms retainOutput_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainTotal (G : SignedGraph (Fin n)) (r : ℕ) :=
  walkedAudit G r + runPayload G r + (retainOutput G r).2

theorem retainTotal_le (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    retainTotal G r ≤ 8 * (binaryWork G r)^2 := by
  have p := runPayload_le G r
  have hp : runPayload G r ≤ (binaryWork G r)^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    rw [indexedRun_eq] at p
    unfold binaryWork
    omega
  have b := retainBudget G hn hr
  have e := sourceBudget G (retainDriver G r).1.val (retainDriver G r).1.property hn hr
  have c := combinedAudit_le G r
  have w := walkReserve G r
  simp only [retainTotal,walkedAudit,retainOutput]
  omega

#print axioms retainTotal_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- The modeled charges include the source scans for internal and final stores.
The physical representation, transfers and remaining control still need bounds. -/
theorem retained_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := retainOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → (retainTotal G r : ℝ) ≤
      8 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  obtain ⟨_,len,eq⟩ := retainOutput_spec G r
  refine ⟨len,eq,?_,fun hn => ?_⟩
  · dsimp only [a]
    rw [eq]
    exact (payload_rate G ε he q).1
  · have hd : 0 < δ := lt_min he one_pos
    have hu : δ ≤ 1 := min_le_right _ _
    have hr : 4 ≤ r := by
      apply Nat.cast_le (α := ℝ) |>.mp
      apply le_trans _ (Nat.le_ceil (4/δ))
      rw [le_div_iff₀ hd]
      norm_num
      linarith
    apply (Nat.cast_le.mpr (retainTotal_le G hn hr)).trans
    push_cast
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (binary_rate G hn δ hd hu) 2) (by norm_num)

#print axioms retained_rate
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Sufficient residual-cost contract for this output vector. A full bit bound
also needs the implementation coverage argument and a proof of the premise. -/
theorem retained_shape (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) (extra : ℕ → ℕ) (A e : ℕ) (two : 2 ≤ e)
    (cap : ∀ r, 2 ≤ n → extra r ≤ A * (binaryWork G r)^e) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := retainOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((retainTotal G r + extra r : ℕ) : ℝ) ≤
      (8 + A) * ((n : ℝ)^(1600720/δ))^e) := by
  intro δ r a
  obtain ⟨len,eq,approx,base⟩ := retained_rate G ε he q
  refine ⟨len,eq,approx,fun hn => ?_⟩
  have hd : 0 < δ := lt_min he one_pos
  have up : δ ≤ 1 := min_le_right _ _
  have one : 1 ≤ (n : ℝ)^(1600720/δ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
  rw [Nat.cast_add,add_mul]
  refine add_le_add ((base hn).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one two) (by norm_num))) ((Nat.cast_le.mpr (cap r hn)).trans ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (binary_rate G hn δ hd up) e) (by positivity)

#print axioms retained_shape
end CorrelationClustering.Astra.Exec.Bits.Radial
