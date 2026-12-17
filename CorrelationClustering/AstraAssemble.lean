import CorrelationClustering.AstraPass
import CorrelationClustering.AstraDepth

namespace CorrelationClustering.Astra.Exec
variable {V : Type*} [DecidableEq V] {vs : List V} {d : V → V → ℚ}

def joinParts (xs : List V) (d : V → V → ℚ) (S U : Finset V) (μ : ℚ)
    (p : V → Option V) (f : V → V) :=
  rep xs (attach U p f (fun l => ∃ a ∈ U, f a = l ∧ ∃ b ∈ S, b ∉ U ∧ d b a < μ/4))

/-- The two recursive calls receive the exact vertex sets computed here.
The heavy call also receives a deterministic ordering of its roots. -/
def assemble (xs : List V) (d : V → V → ℚ) (S : Finset V) (D μ R t : ℚ) (k M : ℕ)
    (light : Finset V → V → V) (heavy : Finset V → List V → V → V) :=
  let out := Grid.outer d (enumerate xs S) k D μ
  let U := out.2
  let ps := passes xs d U R t k M
  let F := codes U light ps
  let H := U.filter (fun v => F v = blank ps)
  let Q := roots (fun a b => decide (d a b ≤ 2*R)) (enumerate xs H)
  let f := if 1 < Q.card then heavy H (enumerate xs Q) else rep xs (fun _ => ())
  joinParts xs d S U μ out.1 (rep xs (splitKey F (blank ps) f))

variable [PseudoMetricSpace V]

theorem join_spec (all : ∀ x, x ∈ vs) (agree : ∀ a b, (d a b : ℝ) = dist a b)
    (S U : Finset V) (pos : V → Finset V) (D μ : ℚ) (B : ℝ) (L : ℕ)
    (hμ : 0 < μ) (room : 128*μ ≤ D) (budget : ∀ v, ∑ w ∈ pos v, dist v w ≤ B)
    (p : V → Option V) (diam : ∀ x ∈ S, ∀ y ∈ S, p x = p y → dist x y ≤ (D : ℝ)/4)
    (pad : ∀ x ∈ S, x ∉ U → ∀ y, dist x y ≤ μ → p x = p y)
    (f : V → V) (solve : Solves pos ((μ : ℝ)/4) L U f) :
    Solves pos D (L + ⌊4 * B / (μ : ℝ)⌋₊) S (joinParts vs d S U μ p f) := by
  let touch := fun l => ∃ a ∈ U, f a = l ∧ ∃ b ∈ S, b ∉ U ∧ d b a < μ/4
  have hp : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hr : 128 * (μ : ℝ) ≤ D := by exact_mod_cast room
  have cmp (b a : V) : d b a < μ/4 ↔ dist b a < (μ : ℝ)/4 := by rw [← agree]; norm_cast
  obtain ⟨close,cut⟩ := attach_spec S U p f μ hp pad
    (fun x hx y hy e => by linarith [solve.1 x hx y hy e]) touch (by simp [touch,cmp])
  have eq := rep_eq all (attach U p f touch)
  refine ⟨?_,?_⟩
  · intro x hx y hy e
    rcases close x y ((eq x y).mp e) with h | ⟨xu,yu,h⟩
    · linarith [diam x hx y hy h]
    · linarith [solve.1 x xu y yu h]
  intro v hv
  let N := (pos v).filter (· ∈ S)
  have bu : ∑ w ∈ N, dist v w ≤ B :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => dist_nonneg)) (budget v)
  rw [← Finset.filter_filter]
  apply extension_cost U f _ μ B hp v N L
    (fun w hw ne => cut v hv w (Finset.mem_filter.mp hw).2 (mt (eq v w).mpr ne)) bu
  intro hu
  refine le_trans (Finset.card_le_card ?_) (solve.2 v hu)
  intro w hw
  obtain ⟨hw,e⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,e⟩

theorem assemble_spec (all : ∀ x, x ∈ vs) (agree : ∀ a b, (d a b : ℝ) = dist a b)
    (S : Finset V) (pos : V → Finset V) (D μ R t : ℚ) (B : ℝ)
    (k M L C : ℕ) (hk : 0 < k) (ht : 0 < t) (scale : R = 8 * (↑(2*k : ℕ) : ℚ) * t)
    (radius : μ = 256 * R) (room : 128 * μ ≤ D)
    (size : Real.log S.card ≤ k) (enough : S.card < 2 ^ k)
    (budget : ∀ v, ∑ w ∈ pos v, dist v w ≤ B)
    (light : Finset V → V → V) (heavy : Finset V → List V → V → V)
    (sm : ∀ P ⊆ S, P.card ≤ M → Solves pos t L P (light P))
    (big : ∀ H ⊆ S, ∀ qs : List V, qs.toFinset ⊆ H → 1 < qs.toFinset.card →
      (H.card : ℝ) ≤ 64 * k * (μ : ℝ) * S.card / D →
      (qs.toFinset.card : ℝ) * (M+1 : ℝ) ≤ 64 * k * (μ : ℝ) * S.card / D →
      (∀ x ∈ H, ∃ q ∈ qs.toFinset, dist x q ≤ 2 * R) →
      Solves pos ((μ : ℝ)/4) C H (heavy H qs)) :
    Solves pos D (k * (L + ⌊2 * B / (t : ℝ)⌋₊) + C + ⌊4 * B / (μ : ℝ)⌋₊) S
      (assemble vs d S D μ R t k M light heavy) := by
  have hR : 0 < R := by rw [scale]; positivity
  have hμ : 0 < μ := by rw [radius]; positivity
  have hr : (μ : ℝ) = 256 * R := by exact_mod_cast radius
  let out := Grid.outer d (enumerate vs S) k D μ
  let U := out.2
  have h := Grid.outer_spec agree (enumerate vs S) k D μ hμ room (by rwa [enum_eq all])
  rw [enum_eq all] at h
  obtain ⟨us,bound,diam,pad⟩ := h
  simp only [enumerate,List.mem_filter,decide_eq_true_eq,all,true_and] at diam pad
  let ps := passes vs d U R t k M
  let F := codes U light ps
  let H := U.filter (fun v => F v = blank ps)
  have hu : H ⊆ U := Finset.filter_subset _ _
  obtain ⟨large,small,paid⟩ := passes_spec all agree U pos R t B k M L hk ht scale
    (log_subset us size) (lt_of_le_of_lt (Finset.card_le_card us) enough) budget light
    (fun P pu => sm P (pu.trans us))
  let near := fun a b => decide (d a b ≤ 2*R)
  let Q := roots near (enumerate vs H)
  have rootsOK := roots_spec (R : ℝ) (by positivity) near (by
    intro a b; rw [← agree]; simp [near]; norm_cast) (enumerate vs H)
  rw [enum_eq all] at rootsOK
  obtain ⟨sub,cover,sep⟩ := rootsOK
  simp only [enumerate,List.mem_filter,decide_eq_true_eq,all,true_and] at cover
  have pack := pack_spec U Q R M (fun v hv =>
    large v (hu (sub hv)) (Finset.mem_filter.mp (sub hv)).2) sep
  let f := if 1 < Q.card then heavy H (enumerate vs Q) else rep vs (fun _ => ())
  have core : Solves pos ((μ : ℝ)/4) C H f := by
    unfold f
    split
    next many =>
      apply big H (hu.trans us) (enumerate vs Q)
      · rwa [enum_eq all]
      · rwa [enum_eq all]
      · exact le_trans (by exact_mod_cast Finset.card_le_card hu) bound
      · rw [enum_eq all]
        exact le_trans (by exact_mod_cast pack) bound
      · rw [enum_eq all]; exact cover
    next few =>
      refine ⟨?_,?_⟩
      · intro x hx y hy _
        obtain ⟨a,ha,da⟩ := cover x hx
        obtain ⟨b,hb,db⟩ := cover y hy
        have e := Finset.card_le_one.mp (le_of_not_gt few) a ha b hb
        subst b
        linarith [dist_triangle x a y,dist_comm a y,show (0 : ℝ) < R by positivity]
      · intro v _
        simp [rep_eq all]
  apply join_spec all agree S U pos D μ B _ hμ room budget out.1 diam pad
  refine split_spec U pos F (blank ps) _ _ _ ?_ paid f core _ (rep_eq all _)
  intro v hv w hw sel e
  have low : t ≤ R := by
    rw [scale]
    exact le_mul_of_one_le_left ht.le (by push_cast; linarith [show (1 : ℚ) ≤ k by exact_mod_cast hk])
  linarith [small v hv w hw sel e,show (t : ℝ) ≤ R by exact_mod_cast low,
    show (0 : ℝ) < R by positivity]

#print axioms join_spec
#print axioms assemble_spec
end CorrelationClustering.Astra.Exec
