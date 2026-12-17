import CorrelationClustering.AstraSourceRun
import CorrelationClustering.AstraSourceCost

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Include the key tests on each idle store request in the emission charge. -/
def sourceEmit (s : LabelSource n (Fin n)) :=
  let v := emitVector (fun i => (sourceRead s i).1)
  (v.1,v.2+sourceTraffic s some [])

theorem sourceEmit_spec (s : LabelSource n (Fin n)) :
    sourceEmit s = ((emitVector (sourceValue s)).1,
      (emitVector (sourceValue s)).2+sweepCost s) := by
  simp only [sourceEmit,sourceTraffic_eq,fun i => (sourceRead_spec s i).1]

#print axioms sourceEmit_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem sourceBudget (G : SignedGraph (Fin n)) (s : LabelSource n (Fin n))
    (hs : s.rows.length ≤ n) {r : ℕ}
    (hn : 2 ≤ n) (hr : 4 ≤ r) : (sourceEmit s).2 ≤ (binaryWork G r)^2 := by
  have h : (n+1)*(n+2)^8+(n+2)^8 ≤ flagLayerCap n := by
    unfold flagLayerCap flagWork
    dsimp only
    ring_nf
    omega
  have bound : flagLayerCap n ≤ seedFee n r := meterSeed (flagMeter n) hn hr
  rw [sourceEmit_spec]
  refine (Nat.add_le_add (emitVector_spec _).2
    ((sweepCost_le s hs).trans (sweepCap_le n))).trans (h.trans (bound.trans ?_))
  have small : seedFee n r ≤ binaryWork G r := by unfold binaryWork; omega
  apply small.trans
  rw [sq]
  cases binaryWork G r with
  | zero => simp
  | succ k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

#print axioms sourceBudget
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceOutput (G : SignedGraph (Fin n)) (r : ℕ) :=
  let d := sourceDriver G r
  let v := sourceEmit d.1
  (v.1,d.2+v.2)

theorem sourceOutput_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    sourceOutput G r = ((outputRun G r).1,
      (outputRun G r).2+sweepCost (sourceDriver G r).1) := by
  have e := (sourceDriver_spec G r).1
  unfold sourceOutput outputRun
  rw [← e]
  simp only [sourceView,sourceEmit_spec,Nat.add_assoc]

#print axioms sourceOutput_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- The modeled charges now include every source key comparison in final output.
This does not cover all internal stores or the remaining machine control. -/
theorem source_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := sourceOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((combinedAudit G r + runPayload G r + a.2 : ℕ) : ℝ) ≤
      4 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  let d := sourceDriver G r
  obtain ⟨len,eq,approx,_⟩ := output_rate G ε he q
  have e : a.1 = (outputRun G r).1 := by
    change (sourceOutput G r).1 = _
    rw [sourceOutput_spec]
  refine ⟨by rw [e]; exact len,?_,?_,fun hn => ?_⟩
  · rw [e]; exact eq
  · rw [e]; exact approx
  · have hd : 0 < δ := lt_min he one_pos
    have upper : δ ≤ 1 := min_le_right _ _
    have hr : 4 ≤ r := by
      apply Nat.cast_le (α := ℝ) |>.mp
      apply le_trans _ (Nat.le_ceil (4/δ))
      rw [le_div_iff₀ hd]
      norm_num
      linarith
    have c : ((sourceEmit d.1).2 : ℝ) ≤ ((n : ℝ)^(1600720/δ))^2 := by
      apply (Nat.cast_le.mpr (sourceBudget G d.1 (sourceDriver_spec G r).2 hn hr)).trans
      push_cast
      exact pow_le_pow_left₀ (by positivity) (binary_rate G hn δ hd upper) 2
    have b : ((combinedAudit G r + runPayload G r + d.2 : ℕ) : ℝ) ≤
        3*((n : ℝ)^(1600720/δ))^2 := by
      have be : d.2 = (meterDriver (flagMeter n) G r).2 :=
        by have ht := congrArg Prod.snd (sourceDriver_spec G r).1; exact ht
      rw [be]
      exact (flag_rate G ε he q).2 hn
    rw [show a.2 = d.2 + (sourceEmit d.1).2 from rfl,← Nat.add_assoc,Nat.cast_add]
    linarith only [b,c]

#print axioms source_rate
end CorrelationClustering.Astra.Exec.Bits.Radial
