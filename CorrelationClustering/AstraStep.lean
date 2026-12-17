import CorrelationClustering.AstraExtend
import CorrelationClustering.AstraPacking
import CorrelationClustering.AstraMoments

namespace CorrelationClustering.Astra
variable {V I : Type*} [DecidableEq V] [PseudoMetricSpace V]

def splitKey [DecidableEq I] (F : V → I) (r : I) (f : V → V) (v : V) :=
  (F v, if F v = r then some (f v) else none)

/-- Split only the residual class. The second loss is charged only at
vertices of that class, even when other parts border it. -/
theorem split_spec [DecidableEq I] (U : Finset V) (pos : V → Finset V)
    (F : V → I) (r : I) (D : ℝ) (A C : ℕ)
    (diam : ∀ v ∈ U, ∀ w ∈ U, F v ≠ r → F v = F w → dist v w < D / 2)
    (paid : ∀ v ∈ U, (((pos v).filter (· ∈ U)).filter (fun w => F w ≠ F v)).card ≤ A)
    (f : V → V) (solve : Solves pos D C (U.filter (fun v => F v = r)) f)
    (g : V → V) (eq : ∀ a b, g a = g b ↔ splitKey F r f a = splitKey F r f b) :
    Solves pos D (A + C) U g := by
  obtain ⟨small,cost⟩ := solve
  let H := U.filter (fun v => F v = r)
  unfold splitKey at eq
  refine ⟨?_,?_⟩
  · intro v hv w hw e
    obtain ⟨same,inner⟩ := Prod.mk.inj ((eq v w).mp e)
    by_cases h : F v = r
    · have h' := same.symm.trans h
      exact small v (Finset.mem_filter.mpr ⟨hv,h⟩) w (Finset.mem_filter.mpr ⟨hw,h'⟩)
        (by simpa [h,h'] using inner)
    exact diam v hv w hw h same
  intro v hv
  let extra := if v ∈ H then (pos v).filter (fun w => w ∈ H ∧ f w ≠ f v) else ∅
  have bound : extra.card ≤ C := by
    unfold extra
    split
    · exact cost v (by assumption)
    · simp
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ extra).trans
    (Nat.add_le_add (paid v hv) bound))
  intro w hw
  obtain ⟨hp,hu,ne⟩ := Finset.mem_filter.mp hw
  by_cases same : F w = F v
  · have diff := mt (eq w v).mpr ne
    by_cases h : F v = r
    · have vh : v ∈ H := Finset.mem_filter.mpr ⟨hv,h⟩
      apply Finset.mem_union_right
      rw [show extra = _ from if_pos vh]
      exact Finset.mem_filter.mpr ⟨hp,Finset.mem_filter.mpr ⟨hu,same.trans h⟩,
        fun e => diff (by simp [same,e])⟩
    · exact (diff (by simp [same,h])).elim
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,hu⟩,same⟩)

#print axioms split_spec

theorem refine_residual [DecidableEq I] (U : Finset V) (pos : V → Finset V)
    (F : V → I) (r : I) (D : ℝ) (A C : ℕ)
    (diam : ∀ v ∈ U, ∀ w ∈ U, F v ≠ r → F v = F w → dist v w < D / 2)
    (paid : ∀ v ∈ U, (((pos v).filter (· ∈ U)).filter (fun w => F w ≠ F v)).card ≤ A)
    (solve : ∃ f, Solves pos D C (U.filter (fun v => F v = r)) f) :
    ∃ g, Solves pos D (A + C) U g := by
  obtain ⟨f,hf⟩ := solve
  obtain ⟨g,eq⟩ := relabel (splitKey F r f)
  exact ⟨g,split_spec U pos F r D A C diam paid f hf g eq⟩

#print axioms refine_residual

/-- If at most one root covers H, a single class suffices. For larger Q,
transfer the recursive solver's diameter through the actual Kruskal tree. -/
theorem heavy_step (H Q : Finset V) (pos : V → Finset V) (μ R : ℝ)
    (hR : 0 < R) (radius : μ = 256 * R) (C : ℕ) (J : JointSep V)
    (link : ∀ x ∈ H, ∀ y ∈ H, dist x y = J.sep x y) (sub : Q ⊆ H)
    (cover : ∀ x ∈ H, ∃ q ∈ Q, dist x q ≤ 2 * R)
    (solve : 1 < Q.card → ∀ hQ : Q.Nonempty, ∃ f : V → V,
      (∀ x ∈ H, ∀ y ∈ H, f x = f y →
        J.mixture (kruskalTree J Q hQ).edges Q.card x y < 1 / (2 * Q.card)) ∧
      ∀ v ∈ H, ((pos v).filter (fun w => w ∈ H ∧ f w ≠ f v)).card ≤ C) :
    ∃ f, Solves pos (μ / 4) C H f := by
  by_cases many : 1 < Q.card
  · have hQ : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨f,diam,cost⟩ := solve many hQ
    refine ⟨f,?_,cost⟩
    intro x hx y hy e
    obtain ⟨a,ha,da⟩ := cover x hx
    obtain ⟨b,hb,db⟩ := cover y hy
    rw [link x hx a (sub ha)] at da
    rw [link y hy b (sub hb)] at db
    obtain ⟨es,path,nd,bottleneck⟩ := (kruskalTree J Q hQ).path a ha b hb
    have hk : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
    rw [link x hx y hy]
    linarith [J.diameter_transfer path nd bottleneck hR hk da db (diam x hx y hy e)]
  obtain ⟨f,eq⟩ := relabel (fun _ : V => ())
  refine ⟨f,?_,?_⟩
  · intro x hx y hy _
    obtain ⟨a,ha,da⟩ := cover x hx
    obtain ⟨b,hb,db⟩ := cover y hy
    have e := Finset.card_le_one.mp (le_of_not_gt many) a ha b hb
    subst b
    linarith [dist_triangle x a y,dist_comm a y]
  · intro v _
    simp [eq]

/-- One complete geometric reduction. Recursive obligations remain only
for small subsets and a nontrivial, size-bounded heavy mixture. -/
theorem geometric_step (S : Finset V) (pos : V → Finset V) (D μ R t B : ℝ)
    (k M L C : ℕ) (hk : 0 < k) (ht : 0 < t) (scale : R = 8 * (↑(2*k : ℕ) : ℝ) * t)
    (radius : μ = 256 * R) (room : 128 * μ ≤ D)
    (size : Real.log S.card ≤ k) (enough : S.card < 2 ^ k)
    (inside : ∀ v ∈ S, pos v ⊆ S)
    (budget : ∀ v ∈ S, ∑ w ∈ pos v, dist v w ≤ B)
    (J : JointSep V) (link : ∀ x ∈ S, ∀ y ∈ S, dist x y = J.sep x y)
    (light : ∀ P ⊆ S, P.card ≤ M → ∃ f, Solves pos t L P f)
    (heavy : ∀ H ⊆ S, ∀ Q ⊆ H, 1 < Q.card →
      (H.card : ℝ) ≤ 64 * k * μ * S.card / D →
      (Q.card : ℝ) * (M+1 : ℝ) ≤ 64 * k * μ * S.card / D →
      ∀ hQ : Q.Nonempty, ∃ f : V → V,
        (∀ x ∈ H, ∀ y ∈ H, f x = f y →
          J.mixture (kruskalTree J Q hQ).edges Q.card x y < 1 / (2 * Q.card)) ∧
        ∀ v ∈ H, ((pos v).filter (fun w => w ∈ H ∧ f w ≠ f v)).card ≤ C) :
    ∃ g, Solves pos D (k * (L + ⌊2 * B / t⌋₊) + C + ⌊4 * B / μ⌋₊) S g := by
  have hR : 0 < R := by rw [scale]; positivity
  have hμ : 0 < μ := by rw [radius]; positivity
  obtain ⟨U,us,bound,extend⟩ := outer_reduction S pos D μ B k hμ room
    (by positivity) size inside budget
  let N := fun v => (pos v).filter (· ∈ U)
  have sizeU : Real.log U.card ≤ (↑(2*k : ℕ) : ℝ) / 2 := by
    push_cast
    by_cases h : U = ∅
    · simp [h]
    have hpos : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    have le : (U.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card us
    linarith [Real.log_le_log hpos le]
  have localSolve (P) (pu : P ⊆ U) (hp : P.card ≤ M) : ∃ f, Solves N t L P f := by
    obtain ⟨f,d,c⟩ := light P (pu.trans us) hp
    refine ⟨f,d,fun v hv => le_trans (Finset.card_le_card ?_) (c v hv)⟩
    intro w hw
    obtain ⟨hw,hcut⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hcut⟩
  have bu (v) (hv : v ∈ U) : ∑ w ∈ N v, dist v w ≤ B :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => dist_nonneg)) (budget v (us hv))
  obtain ⟨F,Q,sub,pack,cover,diam,paid⟩ := light_heavy_split U N R t B ht M L
    (fun v _ w hw => (Finset.mem_filter.mp hw).2) bu localSolve (2*k) (by omega)
    scale sizeU k (lt_of_le_of_lt (Finset.card_le_card us) enough)
  let H := U.filter (fun v => F v = fun _ => none)
  have hu : H ⊆ U := Finset.filter_subset _ _
  have hs := hu.trans us
  apply extend
  refine refine_residual U pos F (fun _ => none) _ _ _ ?_ paid ?_
  · intro x hx y hy sel e
    have hm : (1 : ℝ) ≤ ↑(2*k : ℕ) := by exact_mod_cast (show 1 ≤ 2*k by omega)
    linarith [diam x hx y hy sel e, mul_le_mul_of_nonneg_right hm ht.le]
  apply heavy_step H Q pos μ R hR radius C J (fun x hx y hy => link x (hs hx) y (hs hy))
    sub (fun x hx => cover x (hu hx) (Finset.mem_filter.mp hx).2)
  intro many
  apply heavy H hs Q sub many
  · exact le_trans (by exact_mod_cast Finset.card_le_card hu) bound
  · exact le_trans (by exact_mod_cast pack) bound

#print axioms heavy_step
#print axioms geometric_step
section Recursion
variable {W : Type*} [DecidableEq W]

/-- At each call the current moments supply the metric on the same vertices. -/
noncomputable def JointSep.metric (J : JointSep W) : PseudoMetricSpace W where
  dist := J.sep
  dist_self := J.sep_self
  dist_comm := J.sep_comm
  dist_triangle := J.sep_triangle

def Rounded (J : Moments W) (S : Finset W) (pos : W → Finset W) (D : ℝ) (L : ℕ) : Prop :=
  ∃ g : W → W, (∀ x ∈ S, ∀ y ∈ S, g x = g y → (J []).sep x y < D / 2) ∧
    ∀ x ∈ S, ((pos x).filter (fun y => y ∈ S ∧ g y ≠ g x)).card ≤ L

theorem rounded_base (J : Moments W) (S : Finset W) (pos : W → Finset W)
    (D : ℝ) (hd : 0 < D) : Rounded J S pos D S.card := by
  refine ⟨id,?_,?_⟩
  · intro x _ y _ e
    change x = y at e
    rw [e,JointSep.sep_self]; positivity
  · intro x _
    exact Finset.card_le_card fun _ hw => (Finset.mem_filter.mp hw).2.1

/-- Both recursive calls now use exactly one fewer conditioning level.
The heavy call needs only the indicated bounds on size and inverse diameter. -/
theorem valid_step (S : Finset W) (pos : W → Finset W) (D μ R t B : ℝ)
    (k M L C r : ℕ) (hk : 0 < k) (ht : 0 < t) (hB : 0 ≤ B)
    (scale : R = 8 * (↑(2*k : ℕ) : ℝ) * t) (radius : μ = 256 * R) (room : 128 * μ ≤ D)
    (size : Real.log S.card ≤ k) (enough : S.card < 2 ^ k)
    (J : Moments W) (ok : Valid J pos B (r+1))
    (light : ∀ P ⊆ S, P.card ≤ M → ∀ A, Valid A pos B r → Rounded A P pos t L)
    (heavy : ∀ H ⊆ S, ∀ K : ℕ, 1 < K →
      (H.card : ℝ) ≤ 64 * k * μ * S.card / D →
      (K : ℝ) * (M+1 : ℝ) ≤ 64 * k * μ * S.card / D →
      ∀ A, Valid A pos B r → Rounded A H pos (1/K) C) :
    Rounded J S pos D (k * (L + ⌊2 * B / t⌋₊) + C + ⌊4 * B / μ⌋₊) := by
  letI : PseudoMetricSpace W := (J []).metric
  let N := fun v => (pos v).filter (· ∈ S)
  have bu (v) (_ : v ∈ S) : ∑ w ∈ N v, dist v w ≤ B :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => dist_nonneg)) (ok.base v)
  have weak : Valid J pos B r := ⟨ok.base,fun h len => ok.next h (by omega),
    fun h len => ok.joint h (by omega)⟩
  have sm (P) (ps : P ⊆ S) (hp : P.card ≤ M) : ∃ f, Solves N t L P f := by
    obtain ⟨g,d,c⟩ := light P ps hp J weak
    refine ⟨g,d,fun v hv => le_trans (Finset.card_le_card ?_) (c v hv)⟩
    intro w hw
    obtain ⟨hw,hcut⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hcut⟩
  have core := geometric_step S N D μ R t B k M L C hk ht scale radius room size enough
    (fun _ _ _ hw => (Finset.mem_filter.mp hw).2) bu (J []) (fun _ _ _ _ => rfl) sm
  suffices done : ∃ g, Solves N D (k * (L + ⌊2 * B / t⌋₊) + C + ⌊4 * B / μ⌋₊) S g by
    obtain ⟨g,d,c⟩ := done
    refine ⟨g,d,fun v hv => le_trans (Finset.card_le_card ?_) (c v hv)⟩
    intro w hw
    obtain ⟨hp,hu,e⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,hu⟩,hu,e⟩
  apply core
  intro H hs Q _ many small pack hQ
  let T := kruskalTree (J []) Q hQ
  have hK : 0 ≤ (Q.card : ℝ) := by positivity
  have valid : Valid (J.mix T.edges Q.card hK) pos B r :=
    Moments.mix_valid ok hB hK (by exact_mod_cast T.card_le)
  obtain ⟨g,d,c⟩ := heavy H hs Q.card many small pack _ valid
  refine ⟨g,?_,fun v hv => le_trans (Finset.card_le_card ?_) (c v hv)⟩
  · intro x hx y hy e
    have dxy := d x hx y hy e
    rw [Moments.mix_distance ok] at dxy
    exact dxy.trans_eq (by ring)
  · intro w hw
    obtain ⟨hw,hcut⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hcut⟩

#print axioms rounded_base
#print axioms valid_step
end Recursion
end CorrelationClustering.Astra
