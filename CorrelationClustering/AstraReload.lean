import CorrelationClustering.AstraServe
import CorrelationClustering.AstraBlockSource
import CorrelationClustering.AstraReadBlocks

namespace CorrelationClustering.Astra.Exec
open Bits
variable {n : ℕ}

def reload (G : SignedGraph (Fin n)) (r : ℕ) :=
  let z := serve G r
  let a := History.fetch z.1
  let b := Read.blocks n a.1.length (n+1) a.1
  (b.1.getD [],z.2+a.2+b.2+a.1.length+(n+1))

theorem reload_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    (reload G r).1 = sources G r ∧
    (reload G r).2 ≤ (n+524288)^(2304*r+11550) := by
  let ss := inputTapes G r
  let H := (n+524288)^(384*r+1925)
  have size : massBits ss + ss.length ≤ H := (inputTapes_le G r).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have small : n+1 ≤ H := (show n+1 ≤ n+524288 by omega).trans (Nat.le_self_pow (by omega) _)
  have big : 32 ≤ H := (show 32 ≤ n+524288 by omega).trans (Nat.le_self_pow (by omega) _)
  have len : ss.flatten.length = massBits ss := by simp [List.length_flatten,massBits]
  have count : (sources G r).length = n+1 := by simp [sources]
  have same : (sources G r).map Read.encode = ss := (input_eq G r).symm
  have b := Read.blocks_spec _ (sources_valid G r) ss.flatten.length (by rw [same,len])
  simp only [same,count] at b
  have cap := History.fetch_cost (by omega : 16 ≤ H) ss size
  have cost : (serve G r).2 ≤ H := (serve_spec G r).2
  have total : (serve G r).2+(History.fetch ss).2+
      (Read.blocks n ss.flatten.length (n+1) ss.flatten).2+ss.flatten.length+(n+1) ≤ H^6 := by
    have m := Nat.mul_le_mul_right (H^5) big
    have l : H ≤ H^5 := Nat.le_self_pow (by decide) _
    rw [pow_succ]
    have p : 32*H^5 ≤ H^5*H := by rw [mul_comm (H^5)]; exact m
    have := b.2
    omega
  unfold H at total
  rw [← pow_mul,show (384*r+1925)*6 = 2304*r+11550 by ring] at total
  have eq : (serve G r).1 = ss := (serve_spec G r).1
  simp only [reload,eq,(History.fetch_spec ss).1,b.1,Option.getD_some]
  exact ⟨trivial,total⟩

#print axioms reload_spec
end CorrelationClustering.Astra.Exec
