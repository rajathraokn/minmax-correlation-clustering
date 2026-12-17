import CorrelationClustering.AstraRetainRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def wireEmit (s : Fitted n (Fin n)) :=
  let a := wireStore s.val some []
  let v := emitVector (fun i => (a.1 i).getD i)
  (v.1,v.2+a.2)

theorem wireBudget (G : SignedGraph (Fin n)) (s : Fitted n (Fin n))
    {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) : (wireEmit s).2 ≤ (binaryWork G r)^2 := by
  have h : (n+1)*(n+2)^8+(n+2)^8 ≤ flagLayerCap n := by
    unfold flagLayerCap flagWork
    dsimp only
    ring_nf
    omega
  have bound : flagLayerCap n ≤ seedFee n r := meterSeed (flagMeter n) hn hr
  have small : seedFee n r ≤ binaryWork G r := by unfold binaryWork; omega
  have b := (wireStore_spec s.val some [] s.property).2.trans (wireCap_le n)
  exact (Nat.add_le_add (emitVector_spec _).2 b).trans
    (h.trans (bound.trans (small.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))))

#print axioms wireBudget
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def wireOutput (G : SignedGraph (Fin n)) (r : ℕ) :=
  let d := retainDriver G r
  let a := wireEmit d.1
  (a.1,d.2+a.2)

theorem wireOutput_eq (G : SignedGraph (Fin n)) (r : ℕ) :
    (wireOutput G r).1 = (retainOutput G r).1 := by
  have e := (wireStore_spec (retainDriver G r).1.val some [] (retainDriver G r).1.property).1
  simp only [wireOutput,wireEmit,e,Option.getD_some,retainOutput,sourceEmit_spec]

#print axioms wireOutput_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def wireTotal (G : SignedGraph (Fin n)) (r : ℕ) :=
  walkedAudit G r + runPayload G r + (wireOutput G r).2

theorem wireTotal_le (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    wireTotal G r ≤ 8 * (binaryWork G r)^2 := by
  have p := runPayload_le G r
  have hp : runPayload G r ≤ (binaryWork G r)^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    rw [indexedRun_eq] at p
    unfold binaryWork
    omega
  have b := retainBudget G hn hr
  have e := wireBudget G (retainDriver G r).1 hn hr
  have c := combinedAudit_le G r
  have w := walkReserve G r
  simp only [wireTotal,walkedAudit,wireOutput]
  omega

#print axioms wireTotal_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Sufficient residual-cost contract for this output vector. A full bit bound
also needs the implementation coverage argument and a proof of the premise. -/
theorem wire_shape (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) (extra : ℕ → ℕ) (A e : ℕ) (two : 2 ≤ e)
    (cap : ∀ r, 2 ≤ n → extra r ≤ A * (binaryWork G r)^e) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := wireOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((wireTotal G r + extra r : ℕ) : ℝ) ≤
      (8 + A) * ((n : ℝ)^(1600720/δ))^e) := by
  intro δ r a
  obtain ⟨len,eq,approx,_⟩ := retained_rate G ε he q
  dsimp only [a]
  rw [wireOutput_eq]
  refine ⟨len,eq,approx,fun hn => ?_⟩
  have hd : 0 < δ := lt_min he one_pos
  have up : δ ≤ 1 := min_le_right _ _
  have hr : 4 ≤ r := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil (4/δ))
    rw [le_div_iff₀ hd]
    norm_num
    linarith
  have one : 1 ≤ (n : ℝ)^(1600720/δ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
  rw [Nat.cast_add,add_mul]
  refine add_le_add ((Nat.cast_le.mpr (wireTotal_le G hn hr)).trans ?_)
    ((Nat.cast_le.mpr (cap r hn)).trans ?_) <;> push_cast
  · exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
      (binary_rate G hn δ hd up) 2).trans (pow_le_pow_right₀ one two)) (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (binary_rate G hn δ hd up) e) (by positivity)

#print axioms wire_shape
end CorrelationClustering.Astra.Exec.Bits.Radial
