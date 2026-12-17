import CorrelationClustering.AstraLight

namespace CorrelationClustering.Astra
variable {V I L : Type*} [DecidableEq V] [PseudoMetricSpace V]

def attach (U : Finset V) (p : V → I) (f : V → L) (touch : L → Prop)
    [DecidablePred touch] (x : V) : I ⊕ L :=
  if x ∈ U ∧ ¬touch (f x) then .inr (f x) else .inl (p x)

/-- Every residual class touching a padded vertex at distance below μ/4
lies wholly in that vertex's original part. Reuse the original label there. -/
theorem attach_spec (S U : Finset V) (p : V → I) (f : V → L) (μ : ℝ) (hμ : 0 < μ)
    (pad : ∀ x ∈ S, x ∉ U → ∀ y, dist x y ≤ μ → p x = p y)
    (small : ∀ x ∈ U, ∀ y ∈ U, f x = f y → dist x y < μ / 8)
    (touch : L → Prop) [DecidablePred touch]
    (spec : ∀ l, touch l ↔ ∃ a ∈ U, f a = l ∧ ∃ b ∈ S, b ∉ U ∧ dist b a < μ / 4) :
    let g := attach U p f touch
    (∀ x y, g x = g y → p x = p y ∨ (x ∈ U ∧ y ∈ U ∧ f x = f y)) ∧
    (∀ x ∈ S, ∀ y ∈ S, g x ≠ g y → μ / 4 ≤ dist x y ∨ (x ∈ U ∧ y ∈ U ∧ f x ≠ f y)) := by
  let g : V → I ⊕ L := fun x =>
    if x ∈ U ∧ ¬touch (f x) then .inr (f x) else .inl (p x)
  have glued (x y) (hx : x ∈ U) (hy : y ∈ U) (e : f x = f y) : g x = g y := by
    by_cases h : touch (f y)
    · obtain ⟨a,ha,ea,b,bs,hb,d⟩ := (spec _).mp h
      have pb (z) (hz : z ∈ U) (ez : f z = f y) : p b = p z :=
        pad b bs hb z (by linarith [small a ha z hz (ea.trans ez.symm), dist_triangle b a z])
      have hit : touch (f y) := (spec _).mpr ⟨a,ha,ea,b,bs,hb,d⟩
      simp [g,hx,hy,e,hit,← pb x hx e,← pb y hy rfl]
    · simp [g,hx,hy,e,h]
  have near (x y) (xs : x ∈ S) (hx : x ∉ U) (d : dist x y < μ / 4) : g x = g y := by
    have e := pad x xs hx y (by linarith)
    by_cases hy : y ∈ U
    · have h : touch (f y) := (spec _).mpr ⟨y,hy,rfl,x,xs,hx,d⟩
      simp [g,hx,hy,h,e]
    · simp [g,hx,hy,e]
  refine And.intro ?_ ?_
  · intro x y e
    change g x = g y at e
    unfold g at e
    split_ifs at e with hx hy
    · exact Or.inr ⟨hx.1,hy.1,Sum.inr.inj e⟩
    all_goals first | contradiction | exact Or.inl (Sum.inl.inj e)
  intro x xs y ys ne
  refine or_iff_not_imp_left.mpr fun h => ?_
  have d := lt_of_not_ge h
  have hx : x ∈ U := by_contra fun hx => ne (near x y xs hx d)
  have hy : y ∈ U := by_contra fun hy => ne (near y x ys hy (by rwa [dist_comm])).symm
  exact ⟨hx,hy,fun e => ne (glued x y hx hy e)⟩

#print axioms attach_spec

theorem extend_labels (S U : Finset V) (p : V → I) (f : V → L) (μ : ℝ) (hμ : 0 < μ)
    (pad : ∀ x ∈ S, x ∉ U → ∀ y, dist x y ≤ μ → p x = p y)
    (small : ∀ x ∈ U, ∀ y ∈ U, f x = f y → dist x y < μ / 8) :
    ∃ g : V → I ⊕ L,
      (∀ x y, g x = g y → p x = p y ∨ (x ∈ U ∧ y ∈ U ∧ f x = f y)) ∧
      (∀ x ∈ S, ∀ y ∈ S, g x ≠ g y → μ / 4 ≤ dist x y ∨ (x ∈ U ∧ y ∈ U ∧ f x ≠ f y)) := by
  classical
  let touch := fun l => ∃ a ∈ U, f a = l ∧ ∃ b ∈ S, b ∉ U ∧ dist b a < μ / 4
  exact ⟨_,attach_spec S U p f μ hμ pad small touch (fun _ => Iff.rfl)⟩

/-- Count cuts made by an extension. Pairs already cut in U pay the
recursive loss. Every other cut consumes at least μ/4 of the vertex budget. -/
theorem extension_cost [DecidableEq L] [DecidableEq I] (U : Finset V) (f : V → L)
    (g : V → I) (μ B : ℝ) (hμ : 0 < μ) (v : V) (pos : Finset V) (loss : ℕ)
    (cut : ∀ w ∈ pos, g v ≠ g w → μ / 4 ≤ dist v w ∨ (v ∈ U ∧ w ∈ U ∧ f v ≠ f w))
    (budget : ∑ w ∈ pos, dist v w ≤ B)
    (recCost : v ∈ U → (pos.filter (fun w => w ∈ U ∧ f w ≠ f v)).card ≤ loss) :
    (pos.filter (fun w => g w ≠ g v)).card ≤ loss + ⌊4 * B / μ⌋₊ := by
  let far := pos.filter (fun w => μ / 4 ≤ dist v w)
  have bound : far.card ≤ ⌊4 * B / μ⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ hμ).mpr
    have cost : (far.card : ℝ) * (μ / 4) ≤ B := calc
      _ = ∑ _w ∈ far, μ / 4 := by simp
      _ ≤ ∑ w ∈ far, dist v w := Finset.sum_le_sum fun _ hw => (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w ∈ pos, dist v w := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => dist_nonneg)
      _ ≤ B := budget
    linarith
  by_cases hv : v ∈ U
  · refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ far).trans
      (Nat.add_le_add (recCost hv) bound))
    intro w hw
    obtain ⟨hp,ne⟩ := Finset.mem_filter.mp hw
    rcases cut w hp ne.symm with d | ⟨_,hu,e⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,d⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,hu,e.symm⟩)
  · apply le_trans _ (bound.trans (Nat.le_add_left _ _))
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hp,ne⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hp,(cut w hp ne.symm).resolve_right (fun h => hv h.1)⟩

omit [DecidableEq V] [PseudoMetricSpace V] in
theorem relabel (g : V → I) : ∃ f : V → V, ∀ a b, f a = f b ↔ g a = g b := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨id,fun a => isEmptyElim a⟩
  | inr h =>
    refine ⟨fun a => Function.invFun g (g a), fun a b => ⟨fun e => ?_,congrArg _⟩⟩
    have inv (x : V) : g (Function.invFun g (g x)) = g x := Function.invFun_eq ⟨x,rfl⟩
    simpa only [inv] using congrArg g e

/-- Extend a solution on U to the current vertex set S without splitting
any residual class. The outer diameter leaves slack for a strict bound. -/
theorem extend_solution (S U : Finset V) (pos : V → Finset V) (p : V → I)
    (D μ B : ℝ) (hμ : 0 < μ) (scale : 128 * μ ≤ D) (loss : ℕ)
    (inside : ∀ v ∈ S, pos v ⊆ S)
    (budget : ∀ v ∈ S, ∑ w ∈ pos v, dist v w ≤ B)
    (diam : ∀ x ∈ S, ∀ y ∈ S, p x = p y → dist x y ≤ D / 4)
    (pad : ∀ x ∈ S, x ∉ U → ∀ y, dist x y ≤ μ → p x = p y)
    (solve : ∃ f, Solves pos (μ / 4) loss U f) :
    ∃ g, Solves pos D (loss + ⌊4 * B / μ⌋₊) S g := by
  classical
  obtain ⟨f,small,cost⟩ := solve
  obtain ⟨g,close,cut⟩ := extend_labels S U p f μ hμ pad
    (fun x hx y hy e => by linarith [small x hx y hy e])
  obtain ⟨out,eq⟩ := relabel g
  refine ⟨out,?_,?_⟩
  · intro x hx y hy e
    rcases close x y ((eq x y).mp e) with h | ⟨xu,yu,h⟩
    · linarith [diam x hx y hy h]
    · linarith [small x xu y yu h]
  intro v hv
  have same : ((pos v).filter (fun w => w ∈ S ∧ out w ≠ out v)) = (pos v).filter (fun w => out w ≠ out v) := Finset.filter_congr (fun w hw => and_iff_right (inside v hv hw))
  rw [same]
  exact extension_cost U f out μ B hμ v (pos v) loss
    (fun w hw ne => cut v hv w (inside v hv hw) (mt (eq v w).mpr ne)) (budget v hv) (cost v)

/-- Astra §4. Use a grid of floor(D/(32μ)) rings. The residual is
chosen before its solver, and every solution extends with the stated cost. -/
theorem outer_reduction (S : Finset V) (pos : V → Finset V) (D μ B ℓ : ℝ)
    (hμ : 0 < μ) (scale : 128 * μ ≤ D) (hℓ : 0 ≤ ℓ) (size : Real.log S.card ≤ ℓ)
    (inside : ∀ v ∈ S, pos v ⊆ S)
    (budget : ∀ v ∈ S, ∑ w ∈ pos v, dist v w ≤ B) :
    ∃ U ⊆ S, (U.card : ℝ) ≤ 64 * ℓ * μ * S.card / D ∧
      ∀ loss, (∃ f, Solves pos (μ / 4) loss U f) →
        ∃ g, Solves pos D (loss + ⌊4 * B / μ⌋₊) S g := by
  let m := ⌊D / (32 * μ)⌋₊
  have hd : 0 < D := by linarith
  have den : 0 < 32 * μ := by positivity
  have hm : 0 < m := Nat.floor_pos.mpr ((le_div_iff₀ den).mpr (by linarith))
  have upper : (m : ℝ) * (32 * μ) ≤ D :=
    (le_div_iff₀ den).mp (Nat.floor_le (by positivity))
  have lower : D ≤ (m : ℝ) * 64 * μ := by
    have h : D / (32 * μ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ den).mp h]
  have growth : Real.log S.toList.toFinset.card ≤ (m : ℝ) * (64 * ℓ * μ / D) := by
    rw [Finset.toList_toFinset, ← mul_div_assoc]
    exact size.trans ((le_div_iff₀ hd).mpr (by linarith [mul_le_mul_of_nonneg_left lower hℓ]))
  obtain ⟨r,cs,good,_,_,bound,diam,pad⟩ :=
    padding_bound S.toList S (by simp) m hm _ μ hμ rfl _ growth
  refine ⟨S \ good,Finset.sdiff_subset,?_,?_⟩
  · exact bound.trans (by rw [← mul_div_assoc]; exact le_of_eq (by ring))
  intro loss
  apply extend_solution S _ pos (fun v => firstWithin r v cs) D μ B hμ scale loss inside budget
  · intro x hx y hy e
    exact (diam x (Finset.mem_toList.mpr hx) y (Finset.mem_toList.mpr hy) e).trans (by linarith)
  · intro x hx out
    exact pad x (by_contra fun h => out (Finset.mem_sdiff.mpr ⟨hx,h⟩))

#print axioms extend_solution
#print axioms outer_reduction
end CorrelationClustering.Astra
