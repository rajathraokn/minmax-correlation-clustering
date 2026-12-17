import CorrelationClustering.AstraLight

namespace CorrelationClustering.Astra
variable {V : Type*} [DecidableEq V]

/-- Greedy root selection with a decidable proximity test. -/
def roots (near : V → V → Bool) : List V → Finset V
  | [] => ∅
  | x :: xs =>
    let Q := roots near xs
    if ∃ q ∈ Q, near x q = true then Q else insert x Q

variable [PseudoMetricSpace V]

theorem roots_spec (R : ℝ) (hR : 0 ≤ R) (near : V → V → Bool)
    (spec : ∀ a b, near a b = true ↔ dist a b ≤ 2 * R) (xs : List V) :
    roots near xs ⊆ xs.toFinset ∧
    (∀ x ∈ xs, ∃ q ∈ roots near xs, dist x q ≤ 2 * R) ∧
    ∀ a ∈ roots near xs, ∀ b ∈ roots near xs, a ≠ b → 2 * R < dist a b := by
  induction xs with
  | nil => simp [roots]
  | cons x xs ih =>
    obtain ⟨sub,cover,sep⟩ := ih
    simp only [roots,List.toFinset_cons]
    split
    next hit =>
      obtain ⟨q,hq,hnear⟩ := hit
      refine ⟨sub.trans (Finset.subset_insert _ _),?_,sep⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨q,hq,(spec _ _).mp hnear⟩
      exact cover y hy
    next miss =>
      have far (q) (hq : q ∈ roots near xs) : 2 * R < dist x q := by
        exact lt_of_not_ge (fun e => miss ⟨q,hq,(spec _ _).mpr e⟩)
      refine ⟨Finset.insert_subset_insert x sub,?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨y,Finset.mem_insert_self _ _,by rw [dist_self]; linarith⟩
        obtain ⟨q,hq,d⟩ := cover y hy
        exact ⟨q,Finset.mem_insert_of_mem hq,d⟩
      · intro a ha b hb ne
        rcases Finset.mem_insert.mp ha with rfl | oldA <;>
          rcases Finset.mem_insert.mp hb with rfl | oldB
        · exact (ne rfl).elim
        · exact far _ oldB
        · rw [dist_comm]; exact far _ oldA
        · exact sep _ oldA _ oldB ne

theorem pack_spec (U Q : Finset V) (R : ℝ) (M : ℕ)
    (heavy : ∀ v ∈ Q, M < (U.filter (fun w => dist v w ≤ R)).card)
    (sep : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → 2 * R < dist a b) :
    Q.card * (M+1) ≤ U.card := by
  let ball := fun v => U.filter (fun w => dist v w ≤ R)
  have disj : Q.toSet.PairwiseDisjoint ball := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have da : dist a w ≤ R := (Finset.mem_filter.mp hw).2
    have db : dist b w ≤ R := (Finset.mem_filter.mp hw').2
    linarith [sep a ha b hb ne, dist_triangle a w b, dist_comm w b]
  calc
    _ = ∑ _q ∈ Q, (M + 1) := by simp
    _ ≤ ∑ q ∈ Q, (ball q).card := Finset.sum_le_sum fun q hq =>
      heavy q hq
    _ = (Q.biUnion ball).card := (Finset.card_biUnion disj).symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)

/-- Count balls in the full ambient set U, including previously finalized points. -/
theorem heavy_packing (U H : Finset V) (R : ℝ) (hR : 0 ≤ R) (M : ℕ)
    (heavy : ∀ v ∈ H, M < (U.filter (fun w => dist v w ≤ R)).card) :
    ∃ Q ⊆ H, (∀ v ∈ H, ∃ q ∈ Q, dist v q ≤ 2 * R) ∧ Q.card * (M+1) ≤ U.card := by
  let near := fun a b : V => decide (dist a b ≤ 2 * R)
  let Q := roots near H.toList
  obtain ⟨sub,cover,sep⟩ := roots_spec R hR near (by simp [near]) H.toList
  refine ⟨Q,by simpa using sub,by simpa using cover,?_⟩
  exact pack_spec U Q R M (fun v hv => heavy v (by simpa using sub hv)) sep

/-- Apply the local solver to all light vertices and pack the uncommitted class. -/
theorem light_heavy_split (U : Finset V) (pos : V → Finset V)
    (R t B : ℝ) (ht : 0 < t) (M L : ℕ)
    (inside : ∀ v ∈ U, pos v ⊆ U)
    (budget : ∀ v ∈ U, ∑ w ∈ pos v, dist v w ≤ B)
    (solve : ∀ S ⊆ U, S.card ≤ M → ∃ f, Solves pos t L S f)
    (m : ℕ) (hm : 0 < m) (scale : R = 8 * m * t) (size : Real.log U.card ≤ (m : ℝ) / 2)
    (k : ℕ) (enough : U.card < 2 ^ k) :
    ∃ (F : V → Fin k → Option (Option V × V)) (Q : Finset V),
      Q ⊆ U.filter (fun v => F v = fun _ => none) ∧ Q.card * (M+1) ≤ U.card ∧
      (∀ v ∈ U, F v = (fun _ => none) → ∃ q ∈ Q, dist v q ≤ 2 * R) ∧
      (∀ v ∈ U, ∀ w ∈ U, F v ≠ (fun _ => none) → F v = F w → dist v w < t / 2) ∧
      (∀ v ∈ U, ((pos v).filter (fun w => F w ≠ F v)).card ≤ k * (L + ⌊2 * B / t⌋₊)) := by
  let tests := U.filter (fun c => (U.filter (fun w => dist c w ≤ R)).card ≤ M)
  have sub : tests ⊆ U := Finset.filter_subset _ _
  obtain ⟨F,hit,diam,cost⟩ := local_rounding U tests pos R t B ht M L sub
    (fun _ hc => (Finset.mem_filter.mp hc).2) inside budget solve m hm scale size k
    (lt_of_le_of_lt (Finset.card_le_card sub) enough)
  let H := U.filter (fun v => F v = fun _ => none)
  obtain ⟨Q,hQ,cover,bound⟩ := heavy_packing U H R (by rw [scale]; positivity) M (by
    intro v hv
    obtain ⟨hv,empty⟩ := Finset.mem_filter.mp hv
    exact lt_of_not_ge (fun e => hit v (Finset.mem_filter.mpr ⟨hv,e⟩) empty))
  exact ⟨F,Q,hQ,bound,fun v hv h => cover v (Finset.mem_filter.mpr ⟨hv,h⟩),diam,cost⟩

#print axioms heavy_packing
#print axioms light_heavy_split
end CorrelationClustering.Astra
