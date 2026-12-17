import CorrelationClustering.AstraDriveBound
import CorrelationClustering.AstraRadialRoot

namespace CorrelationClustering.Astra.Exec
variable {n : ℕ}

def radialProc (n r : ℕ) : RoundProc n := fun dec B w =>
  @radialRoot (Fin n) dec (List.finRange n) B r w

theorem radialSpec (n r : ℕ) : RoundSpec r (radialProc n r) (ratioFee n r+ratioFee n r) := by
  intro B w hn _ hb safe
  obtain ⟨eq,a⟩ := radialRoot_spec (by simp : ∀ i : Fin n, i ∈ List.finRange n)
    (List.nodup_finRange n) B r w (by simpa using hn) (by simpa using hb) (by simpa using safe)
  rw [List.length_finRange] at a
  refine ⟨eq,?_⟩
  rw [ratioFee,← add_mul]
  exact Nat.mul_le_mul_right _ a

def radialRun (G : SignedGraph (Fin n)) (r : ℕ) := drive G r (radialProc n r)
def radialWork (G : SignedGraph (Fin n)) (r : ℕ) := driveWork G r (radialProc n r)

theorem radialRun_eq (G : SignedGraph (Fin n)) (r : ℕ) :
    (radialRun G r).1 = (vertexRun G r).1 :=
  (drive_spec G r _ (radialSpec n r)).1.trans (readRun_spec G r).1

theorem radial_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := radialRun G r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → z.2 ≤ radialWork G r ∧ radialWork G r ≤ n^(800360*⌈1/ε⌉₊)) := by
  apply drive_fin G ε he q _ (radialSpec n _)
  have two : 2 ≤ n+524288 := by omega
  have a := scaleCap_power n ⌈4/ε⌉₊
  have b := Rate.plus two a a
  unfold ratioFee
  rw [add_mul]
  exact (Rate.plus two b b).trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms radialSpec
#print axioms radialRun_eq
#print axioms radial_fin
end CorrelationClustering.Astra.Exec
