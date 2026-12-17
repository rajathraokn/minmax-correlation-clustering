import CorrelationClustering.AstraAssembleMatrix
import CorrelationClustering.AstraZBranchBits

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Reuse the directly constructed table for all candidate and column scans. -/
def zBuilt (xs : List (Fin n)) (read : Query (Fin n)) : LabelSource n (Fin n) × ℕ :=
  let tab := assembledMatrix xs read
  let get := withBits tab.1.1
  let rows := xs.map fun b => (b,zFirst xs get b xs)
  (⟨rows.map (fun p => (p.1,p.2.1)),id⟩,tab.2+(rows.map (fun p => p.2.2)).sum)

theorem zBuilt_spec (xs : List (Fin n)) (read : Query (Fin n)) :
    (zBuilt xs read).1 = (sourceZero xs read).1 ∧
    (zBuilt xs read).2 ≤ zCap n xs.length + matrixFrames xs.length + (Mix.zero xs read).2 := by
  have e : zBuilt xs read =
      ((zPaid xs read).1,matrixFrames xs.length + (zPaid xs read).2) := by
    simp only [zBuilt,assembledMatrix_eq,zPaid]
  rw [e]
  obtain ⟨eq,b⟩ := zPaid_spec xs read
  exact ⟨eq,by dsimp only; omega⟩

#print axioms zBuilt_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem assembleBudget (n r : ℕ) :
    zCap n n + matrixFrames n ≤ (seedFee n r)^2 + seedFee n r := by
  apply Nat.add_le_add (zCap_seed n r)
  apply le_trans _ (trafficSeed n r)
  unfold matrixFrames zeroControl
  ring_nf
  omega

#print axioms assembleBudget
end CorrelationClustering.Astra.Exec.Bits.Radial
