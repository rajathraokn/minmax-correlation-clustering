import CorrelationClustering.AstraRatioCost
import CorrelationClustering.AstraProbe

namespace CorrelationClustering.Astra.Exec.Bits.Ratio
variable {V : Type*} [DecidableEq V] {xs : List V}

theorem size_bound (all : ∀ i, i ∈ xs) (S : Finset V) : S.card ≤ xs.length :=
  (Finset.card_le_card (show S ⊆ xs.toFinset from fun i _ =>
    List.mem_toFinset.mpr (all i))).trans (List.toFinset_card_le _)

theorem term_sum (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (T : Finset V) (f : V → Term) :
    (((enumerate xs T).map f).map value).sum = ∑ x ∈ T, value (f x) := by
  have clean : (enumerate xs T).Nodup := nd.filter _
  rw [List.map_map,← List.sum_toFinset _ clean,enum_eq all]
  rfl

def delta (bad outer : Finset V) (c : V) : Term :=
  (if c ∈ bad then 1 else 0,if c ∈ outer then bad.card else 0,outer.card)

theorem delta_value (bad outer : Finset V) (c : V) :
    value (delta bad outer c) = revealDelta bad outer c := by
  by_cases a : c ∈ bad <;> by_cases b : c ∈ outer <;> simp [value,delta,revealDelta,a,b]

def center (xs : List V) (bad outer : V → Finset V) (T : Finset V) (c : V) :=
  check ((enumerate xs T).map fun x => delta (bad x) (outer x) c)

theorem center_eq (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (bad outer : V → Finset V)
    (T : Finset V) (c : V) :
    (center xs bad outer T c).1 = decide (∑ x ∈ T, revealDelta (bad x) (outer x) c ≤ 0) := by
  simp only [center,check_eq,term_sum all nd,delta_value]

theorem center_cost (all : ∀ i, i ∈ xs) (bad outer : V → Finset V) (T : Finset V) (c : V)
    {H : ℕ} (big : 16 ≤ H) (size : xs.length ≤ H) : (center xs bad outer T c).2 ≤ H^27 := by
  apply check_cost big
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans size
  intro t ht
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
  have a := size_bound all (bad x)
  have b := size_bound all (outer x)
  unfold Small delta
  split_ifs <;> simp only <;> omega

#print axioms center_eq
#print axioms center_cost
end CorrelationClustering.Astra.Exec.Bits.Ratio
