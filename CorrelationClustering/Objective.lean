import CorrelationClustering.Base

namespace CorrelationClustering
namespace SignedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SignedGraph V)

/-- The largest vertex disagreement; it is zero on the empty graph. -/
def maxCost {L : Type*} [DecidableEq L] (f : V → L) : ℕ :=
  Finset.univ.sup (G.cost f)

theorem maxCost_le_iff {L : Type*} [DecidableEq L] (f : V → L) (B : ℕ) :
    G.maxCost f ≤ B ↔ ∀ v, G.cost f v ≤ B := by
  simp [maxCost, Finset.sup_le_iff]

theorem cost_le_maxCost {L : Type*} [DecidableEq L] (f : V → L) (v : V) :
    G.cost f v ≤ G.maxCost f := by
  exact (G.maxCost_le_iff f (G.maxCost f)).mp le_rfl v

theorem budget_iff_maxCost_le (q : V → V) (B : ℕ) :
    G.Budget q B ↔ G.maxCost q ≤ B := by
  exact (G.maxCost_le_iff q B).symm

/-- A vertex can disagree with each other vertex at most once. -/
theorem cost_le_card_sub_one {L : Type*} [DecidableEq L] (f : V → L) (v : V) :
    G.cost f v ≤ Fintype.card V - 1 := by
  have hd : Disjoint (G.posErr f v) (G.negErr f v) :=
    (G.signs_disjoint v).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hs : G.posErr f v ∪ G.negErr f v ⊆ Finset.univ.erase v := by
    intro w hw
    apply Finset.mem_erase.mpr
    constructor
    · intro heq
      subst w
      rcases Finset.mem_union.mp hw with hp | hn
      · exact G.pos_irrefl v (Finset.mem_filter.mp hp).1
      · exact G.neg_irrefl v (Finset.mem_filter.mp hn).1
    · exact Finset.mem_univ w
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd] at hc
  simpa [cost] using hc

theorem maxCost_le_card_sub_one {L : Type*} [DecidableEq L] (f : V → L) :
    G.maxCost f ≤ Fintype.card V - 1 := by
  exact (G.maxCost_le_iff f _).mpr (G.cost_le_card_sub_one f)

end SignedGraph
end CorrelationClustering
