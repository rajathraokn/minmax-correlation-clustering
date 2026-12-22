import Polylog.Learn

/-! A learned cut has an integer multiplicity for each trial, and one
fixed right-hand side. Its coefficients never use earlier LP solutions. -/
namespace Polylog.Grid.Trials
variable {A I X : Type} {S : Finset A} {F : Trials A I}
variable {ask : (A → ℚ) → Option I} {proj : (A → ℚ) → A → ℚ}
variable {K : Set (A → ℚ)} {G μ : ℚ}

def value (s : I → X → ℚ) (l : List I) (x : X) :=
  (l.map (fun i => s i x)).sum

theorem learn {k : ℕ} (hk : 0 < k)
    (p : F.Oracle S ask proj (1/k) K (k^2) G)
    (margin : G + 3*S.card < 2*k*μ) {x} (hx : x ∈ K)
    (s : I → X → ℚ) (valid : X → Prop)
    (lift : ∀ a, valid a → ∃ y ∈ K, ∀ i, s i a ≤ F.slack S i y)
    (impossible : ∀ z ∈ K, ¬ F.Pass S z) :
    ∃ l, F.run ask proj (1/k) (k^2) x = .inr l ∧ l.length = k^2 ∧
      (∀ a, valid a → value s l a ≤ (k:ℚ)^2*μ) ∧
      (∀ d, (∀ i, μ < s i d) → (k:ℚ)^2*μ < value s l d) := by
  have res := separate hk p margin hx
  cases h : F.run ask proj (1/k) (k^2) x with
  | inl z =>
    rw [h] at res
    exact (impossible z res.1 res.2).elim
  | inr l =>
    rw [h] at res
    refine ⟨l,rfl,res.1,fun a ha => ?_,fun d hd => ?_⟩
    · obtain ⟨y,hy,le⟩ := lift a ha
      have b := res.2 y hy
      rw [res.1,Nat.cast_pow] at b
      refine le_trans ?_ b.le
      clear res h b
      unfold value
      induction l with
      | nil => exact le_rfl
      | cons i l ih =>
        simp only [List.map_cons,List.sum_cons]
        exact add_le_add (le i) ih
    · have hlen : 0 < l.length := res.1.symm ▸ (pow_pos hk 2)
      rw [← Nat.cast_pow,← res.1]
      clear res h
      unfold value
      induction l with
      | nil => simp at hlen
      | cons i l ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
          Nat.cast_one,add_mul,one_mul]
        cases l with
        | nil => simpa using hd i
        | cons j l => rw [add_comm _ μ]; exact add_lt_add (hd i) (ih (by simp))

theorem mesh_ok (k : ℕ) : mesh (k^2) = ((1/(k:ℚ))^2)^2 := by
  simp [mesh]

end Polylog.Grid.Trials
