import CorrelationClustering.AstraStateBudget
import CorrelationClustering.AstraStoreRun

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {xs : List V}

def stateBudget (xs : List V) (r : ℕ) (rs : List (Row V)) :=
  Bits.stateGrow (keys xs r) (dense xs r rs) (right rs) (height xs.length)
    (indices rs) (indices rs) ∅

theorem stateBudget_le (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V)
    (r B : ℕ) (hb : B ≤ xs.length) :
    stateBudget xs r (rows xs pos neg B r) ≤ (xs.length+524288)^(3000*r+15000) := by
  let rs := rows xs pos neg B r
  let H := (xs.length+524288)^(24*r+120)
  have dim := dimensions xs pos neg r B
  have fit : Bits.Limits (Fintype.card (Ids rs)) (Fintype.card (Vars xs r)) (height xs.length)
      (H^30) := by
    intro i le
    unfold H
    rw [← pow_mul,show (24*r+120)*30 = 720*r+3600 by ring]
    exact solverBits_power xs pos neg r B i le
  have path := budget_width all nd pos neg r B hb
  have h := Bits.stateGrow_le (keys xs r) (dense xs r rs) (right rs) (height xs.length)
    (indices rs) (indices rs) ∅ _ (fun s => (path s).1) fit
  have cost := h.trans (Bits.state_power dim.big dim.count dim.size dim.lim)
  rw [← pow_mul,show (24*r+120)*125 = 3000*r+15000 by ring] at cost
  exact cost

variable {n : ℕ}
def allStates (G : SignedGraph (Fin n)) (r : ℕ) :=
  let xs := List.finRange n
  ∑ B ∈ Finset.range (n+1), stateBudget xs r (rows xs G.pos G.neg B r)

theorem allStates_le (G : SignedGraph (Fin n)) (r : ℕ) :
    allStates G r ≤ (n+524288)^(3000*r+15001) := by
  have per (B : ℕ) (h : B ∈ Finset.range (n+1)) :=
    stateBudget_le (by simp : ∀ i : Fin n, i ∈ List.finRange n) (List.nodup_finRange n)
      G.pos G.neg r B (by simpa only [List.length_finRange] using Nat.le_of_lt_succ (Finset.mem_range.mp h))
  have a := Finset.sum_le_sum per
  rw [List.length_finRange,Finset.sum_const,Finset.card_range,smul_eq_mul] at a
  have b := Rate.times (Rate.small (show n+1 ≤ n+524288 by omega)) (le_refl ((n+524288)^(3000*r+15000)))
  exact a.trans (b.trans (Nat.pow_le_pow_right (by omega) (by omega)))

def memoryWork (G : SignedGraph (Fin n)) (r : ℕ) := storeWork G r + allStates G r

theorem memory_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := vertexRun G r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → memoryWork G r ≤ n^(800280*⌈1/ε⌉₊)) := by
  intro r z
  refine ⟨(vertexRun_fin G ε he q).1,fun hn => ?_⟩
  have total := Rate.plus (by omega : 2 ≤ n+524288) (storeWork_le G r) (allStates_le G r)
  apply le_trans _ (remove_offset hn ε he 4445 22234)
  exact total.trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms stateBudget_le
#print axioms allStates_le
#print axioms memory_fin
end CorrelationClustering.Astra.Exec
