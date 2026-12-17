import CorrelationClustering.AstraControlRun
import CorrelationClustering.AstraHistoryBoot

namespace CorrelationClustering.Astra.Exec
open Bits History
variable {n : ℕ} {σ : Type*}

def indexMemory (G : SignedGraph (Fin n)) (r : ℕ) (step : Driver σ) (k : ℕ) (s : σ) :=
  boot (buildIndices G r).1 step k s

theorem indexMemory_spec (G : SignedGraph (Fin n)) (r : ℕ) (step : Driver σ)
    (k : ℕ) (s : σ) (fuel : k ≤ phaseWork G r) :
    let bits := (inputTapes G r).flatten
    let w := bits.length.size
    let a := ideal (step w) k s (contents 0 bits)
    let z := indexMemory G r step k s
    z.1.1 = a.1 ∧ Holds a.2 z.1.2 ∧ z.1.2.length ≤ (bits.length+k)*(w+1) ∧
    z.2 ≤ (n+524288)^(17780*r+88940) := by
  let H := (n+524288)^(4445*r+22235)
  have length (ss : List Tape) : ss.flatten.length = massBits ss := by
    simp [List.length_flatten,massBits]
  have size : (inputTapes G r).flatten.length + (inputTapes G r).length ≤ H := by
    rw [length]
    exact (inputTapes_le G r).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have big : 8 ≤ H := (show 8 ≤ n+524288 by omega).trans (Nat.le_self_pow (by omega) _)
  have price := bootFee_le big size (fuel.trans (phaseWork_le G r))
  obtain ⟨eq,h,space,time⟩ := boot_spec (inputTapes G r) step k s
  have cap := time.trans price
  unfold H at cap
  rw [← pow_mul,show (4445*r+22235)*4 = 17780*r+88940 by ring] at cap
  simp only [indexMemory,(buildIndices_spec G r).1]
  exact ⟨eq,h,space,cap⟩

/-- An optional memory simulation envelope. The controller's own
computation needs a separate bound. -/
theorem indexMemory_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (hn : 2 ≤ n)
    (step : Driver σ) (k : ℕ) (s : σ) (fuel : k ≤ phaseWork G ⌈4/ε⌉₊) :
    let r := ⌈4/ε⌉₊
    controlWork G r + (indexMemory G r step k s).2 ≤ n^(3201220*⌈1/ε⌉₊) := by
  intro r
  have a := (indexMemory_spec G r step k s fuel).2.2.2
  have b := Rate.plus (by omega : 2 ≤ n+524288) (controlWork_le G r) a
  apply le_trans _ (remove_offset hn ε he 17780 88941)
  exact b.trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms indexMemory_spec
#print axioms indexMemory_fin
end CorrelationClustering.Astra.Exec
