import MinMaxCorrelationClustering

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open UnitBox

/-- The factor is at most n^ε once n exceeds an ε-dependent threshold. -/
theorem astra_eventual :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ r B N : ℕ,
      ∀ {n : ℕ}, N ≤ n → ∀ G : SignedGraph (Fin n), ∃ g : Fin n → Fin n,
        (G.maxCost g : ℝ) ≤ (n : ℝ)^ε * optimalLoad G ∧
        ∃ t ≤ B * n^(d*⌈1/min ε 1⌉₊), Nonempty (Turing.TM2OutputsInTime
          (astraMachine r) (flareInput G) (some (outputBits g)) t) := by
  obtain ⟨d,h⟩ := astra_minmax
  refine ⟨d*2, fun ε he => ?_⟩
  have hp := half_pos he
  obtain ⟨r,C,B,alg⟩ := h (ε/2) hp
  have grow : Filter.Tendsto (fun n : ℕ => (n : ℝ)^(ε/2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (grow.eventually (Filter.eventually_ge_atTop C))
  have exp : ⌈1/min (ε/2) 1⌉₊ ≤ 2*⌈1/min ε 1⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    have hδ : 0 < min ε 1 := by positivity
    have hδ' : 0 < min (ε/2) 1 := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil (1/min ε 1)) (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_div_assoc,div_le_div_iff₀ hδ' hδ]
    cases le_total (ε/2) 1 with
    | inl hle => rw [min_eq_left hle]; linarith [min_le_left ε (1:ℝ)]
    | inr hle => rw [min_eq_right hle]; linarith [min_le_right ε (1:ℝ)]
  refine ⟨r,B,max 2 N,?_⟩
  intro n hn G
  obtain ⟨hn₂,hnN⟩ := max_le_iff.mp hn
  obtain ⟨g,bound,_,run⟩ := alg G
  obtain ⟨t,ht,ok⟩ := run hn₂
  refine ⟨g,bound.trans ?_,t,ht.trans ?_,ok⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (hN n hnN) (show 0 ≤ (n:ℝ)^(ε/2) by positivity)
    rwa [← Real.rpow_add (by positivity : 0 < (n:ℝ)),add_halves] at hmul
  · rw [Nat.mul_assoc d 2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left d exp))

end CorrelationClustering.Astra.Exec.Bits.Radial.Device
