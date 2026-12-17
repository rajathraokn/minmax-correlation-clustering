import CorrelationClustering.AstraHalf

namespace CorrelationClustering.Astra
variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V]

/-- Every designated vertex is padded in at least one of the returned rounds.
The same input points are used in each round. Only the test set shrinks. -/
theorem padding_rounds (points : List V) (tests : Finset V) (sub : tests ⊆ points.toFinset)
    (m : ℕ) (hm : 0 < m) (D t : ℝ) (ht : 0 < t) (scale : D = 8 * m * t)
    (size : Real.log points.toFinset.card ≤ (m : ℝ) / 2)
    (k : ℕ) (enough : tests.card < 2 ^ k) :
    ∃ parts : List (V → Option V), parts.length = k ∧
      (∀ f ∈ parts, ∀ u ∈ points, ∀ w ∈ points, f u = f w → dist u w ≤ D) ∧
      (∀ v ∈ tests, ∃ f ∈ parts, ∀ w, dist v w ≤ t → f v = f w) := by
  induction k generalizing tests with
  | zero =>
    have empty : tests = ∅ := Finset.card_eq_zero.mp (by simpa using enough)
    exact ⟨[], by simp [empty]⟩
  | succ k ih =>
    obtain ⟨r,cs,good,_,contained,half,diam,pad⟩ :=
      half_padding points tests sub m hm D t ht scale size
    have fewer : (tests \ good).card < 2 ^ k := by
      rw [Finset.card_sdiff contained]
      rw [pow_succ] at enough
      omega
    obtain ⟨parts,len,diameters,covered⟩ := ih _ (Finset.sdiff_subset.trans sub) fewer
    let f := fun v => firstWithin r v cs
    refine ⟨f :: parts, by simp [len], ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | old
      · exact diam
      · exact diameters g old
    · intro v hv
      by_cases h : v ∈ good
      · exact ⟨f, List.mem_cons_self, pad v h⟩
      · obtain ⟨g,hg,hpad⟩ := covered v (Finset.mem_sdiff.mpr ⟨hv,h⟩)
        exact ⟨g, List.mem_cons_of_mem _ hg, hpad⟩

#print axioms padding_rounds
end CorrelationClustering.Astra
