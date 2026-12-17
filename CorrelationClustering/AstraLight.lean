import CorrelationClustering.AstraBoundary
import CorrelationClustering.AstraRounds

namespace CorrelationClustering.Astra
variable {V I : Type*} [DecidableEq V] [DecidableEq I] [PseudoMetricSpace V]

/-- The recursive call pays for positive cuts internal to the given subset. -/
def Solves (pos : V → Finset V) (t : ℝ) (L : ℕ) (S : Finset V) (f : V → V) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, f a = f b → dist a b < t / 2) ∧
  ∀ v ∈ S, ((pos v).filter (fun w => w ∈ S ∧ f w ≠ f v)).card ≤ L

/-- Keep each child cluster hit by a certified test in this pass. -/
def retain (tests : Finset V) (p : V → I) (f : I → V → V) (v : V) :=
  let key := fun x => (p x, f (p x) x)
  if ∃ c ∈ tests, key c = key v then some (key v) else none

theorem retain_spec (U tests : Finset V) (pos : V → Finset V) (p : V → I)
    (t B : ℝ) (ht : 0 < t) (L : ℕ) (sub : tests ⊆ U)
    (padded : ∀ c ∈ tests, ∀ w, dist c w ≤ t → p c = p w)
    (inside : ∀ v ∈ U, pos v ⊆ U)
    (budget : ∀ v ∈ U, ∑ w ∈ pos v, dist v w ≤ B)
    (f : I → V → V) (hf : ∀ i, (∃ c ∈ tests, p c = i) →
      Solves pos t L (U.filter (fun w => p w = i)) (f i)) :
    let g := retain tests p f
    (∀ c ∈ tests, g c ≠ none) ∧
    (∀ v ∈ U, ∀ w ∈ U, g v ≠ none → g v = g w → dist v w < t / 2) ∧
    (∀ v ∈ U, ((pos v).filter (fun w => g w ≠ g v)).card ≤ L + ⌊2 * B / t⌋₊) := by
  let S := fun i => U.filter (fun w => p w = i)
  let key := fun v => (p v, f (p v) v)
  let keep := fun k => ∃ c ∈ tests, key c = k
  let g := fun v => if keep (key v) then some (key v) else none
  change (∀ c ∈ tests, g c ≠ none) ∧
    (∀ v ∈ U, ∀ w ∈ U, g v ≠ none → g v = g w → dist v w < t / 2) ∧
    (∀ v ∈ U, ((pos v).filter (fun w => g w ≠ g v)).card ≤ L + ⌊2 * B / t⌋₊)
  have kept (v) : g v ≠ none ↔ keep (key v) := by simp [g]
  have mem (v) (hv : v ∈ U) : v ∈ S (p v) := Finset.mem_filter.mpr ⟨hv,rfl⟩
  have safe (v) (hv : v ∈ U) (sel : g v ≠ none) :
      Protected p t v ∧ Solves pos t L (S (p v)) (f (p v)) := by
    obtain ⟨c,hc,eq⟩ := (kept v).mp sel
    have pad := padded c hc
    obtain ⟨pc,fc⟩ := Prod.mk.inj eq
    rw [pc] at fc pad
    have sol := hf (p v) ⟨c,hc,pc⟩
    exact ⟨⟨c, sol.1 c (Finset.mem_filter.mpr ⟨sub hc,pc⟩) v (mem v hv) fc,
      fun w h => (pad w h).symm⟩, sol⟩
  refine ⟨fun c hc => (kept c).mpr ⟨c,hc,rfl⟩,?_,?_⟩
  · intro v hv w hw sel eq
    have sw : g w ≠ none := eq ▸ sel
    simp only [g, if_pos ((kept v).mp sel), if_pos ((kept w).mp sw), Option.some.injEq] at eq
    obtain ⟨pw,fw⟩ := Prod.mk.inj eq
    rw [← pw] at fw
    exact (safe v hv sel).2.1 v (mem v hv) w (Finset.mem_filter.mpr ⟨hw,pw.symm⟩) fw
  intro v hv
  let cuts := (pos v).filter (fun w => g w ≠ g v)
  let ext := cuts.filter (fun w => p w ≠ p v)
  have split (w) (h : w ∈ cuts) : g v ≠ none ∨ g w ≠ none := by
    by_cases e : g v = none
    · exact Or.inr (fun ew => (Finset.mem_filter.mp h).2 (ew.trans e.symm))
    exact Or.inl e
  have cost : ext.card ≤ ⌊2 * B / t⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ ht).mpr
    have b := boundary_budget p t B v (pos v) ext
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      (fun _ hw => (Finset.mem_filter.mp hw).2) (by
        intro w hw
        have h := (Finset.mem_filter.mp hw).1
        exact (split w h).imp (fun e => (safe v hv e).1)
          (fun e => (safe w (inside v hv (Finset.mem_filter.mp h).1) e).1)) (budget v hv)
    linarith
  by_cases active : ∃ c ∈ tests, p c = p v
  · refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ ext).trans
      (Nat.add_le_add ((hf _ active).2 v (mem v hv)) cost))
    intro w hw
    obtain ⟨hp,ne⟩ := Finset.mem_filter.mp hw
    by_cases e : p w = p v
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hp, Finset.mem_filter.mpr ⟨inside v hv hp,e⟩, fun same => ne ?_⟩)
      have eq : key w = key v := by simp [key,e,same]
      simp only [g,eq]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,e⟩)
  · apply le_trans _ (le_add_self.trans (Nat.add_le_add_left cost L))
    apply Finset.card_le_card
    intro w hw
    refine Finset.mem_filter.mpr ⟨hw,fun e => active ?_⟩
    rcases split w hw with h | h
    · obtain ⟨c,hc,eq⟩ := (kept v).mp h
      exact ⟨c,hc,(Prod.mk.inj eq).1⟩
    · obtain ⟨c,hc,eq⟩ := (kept w).mp h
      exact ⟨c,hc,(Prod.mk.inj eq).1.trans e⟩

#print axioms retain_spec

/-- Keep exactly the recursive clusters meeting a padded test. The common
label none pools all other vertices, including those from large parts. -/
theorem light_round (U tests : Finset V) (pos : V → Finset V) (p : V → I)
    (D t B : ℝ) (ht : 0 < t) (M L : ℕ) (sub : tests ⊆ U)
    (light : ∀ c ∈ tests, (U.filter (fun w => dist c w ≤ D)).card ≤ M)
    (diam : ∀ a ∈ U, ∀ b ∈ U, p a = p b → dist a b ≤ D)
    (inside : ∀ v ∈ U, pos v ⊆ U)
    (budget : ∀ v ∈ U, ∑ w ∈ pos v, dist v w ≤ B)
    (solve : ∀ S ⊆ U, S.card ≤ M → ∃ f, Solves pos t L S f) :
    ∃ g : V → Option (I × V),
      (∀ c ∈ tests, (∀ w, dist c w ≤ t → p c = p w) → g c ≠ none) ∧
      (∀ v ∈ U, ∀ w ∈ U, g v ≠ none → g v = g w → dist v w < t / 2) ∧
      (∀ v ∈ U, ((pos v).filter (fun w => g w ≠ g v)).card ≤ L + ⌊2 * B / t⌋₊) := by
  classical
  let S := fun i => U.filter (fun w => p w = i)
  have get (i : I) : ∃ f, (∃ c ∈ tests, p c = i) → Solves pos t L (S i) f := by
    by_cases h : ∃ c ∈ tests, p c = i
    · obtain ⟨c,hc,rfl⟩ := h
      have small : (S (p c)).card ≤ M := by
        apply le_trans _ (light c hc)
        apply Finset.card_le_card
        intro w hw
        obtain ⟨hw,eq⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hw,diam c (sub hc) w hw eq.symm⟩
      obtain ⟨f,hf⟩ := solve _ (Finset.filter_subset _ _) small
      exact ⟨f,fun _ => hf⟩
    · exact ⟨id, fun e => (h e).elim⟩
  choose f hf using get
  let good := tests.filter (fun c => ∀ w, dist c w ≤ t → p c = p w)
  obtain ⟨hits,diameter,cost⟩ := retain_spec U good pos p t B ht L
    ((Finset.filter_subset _ _).trans sub) (fun _ hc => (Finset.mem_filter.mp hc).2)
    inside budget f (by
      rintro i ⟨c,hc,e⟩
      exact hf i ⟨c,(Finset.mem_filter.mp hc).1,e⟩)
  exact ⟨_,fun c hc pad => hits c (Finset.mem_filter.mpr ⟨hc,pad⟩),diameter,cost⟩

#print axioms light_round

/-- Astra §2.3. The all-none class is the residual. Each other class
inherits the strict diameter bound of a selected recursive cluster. -/
theorem local_rounding (U tests : Finset V) (pos : V → Finset V)
    (D t B : ℝ) (ht : 0 < t) (M L : ℕ) (sub : tests ⊆ U)
    (light : ∀ c ∈ tests, (U.filter (fun w => dist c w ≤ D)).card ≤ M)
    (inside : ∀ v ∈ U, pos v ⊆ U)
    (budget : ∀ v ∈ U, ∑ w ∈ pos v, dist v w ≤ B)
    (solve : ∀ S ⊆ U, S.card ≤ M → ∃ f, Solves pos t L S f)
    (m : ℕ) (hm : 0 < m) (scale : D = 8 * m * t) (size : Real.log U.card ≤ (m : ℝ) / 2)
    (k : ℕ) (enough : tests.card < 2 ^ k) :
    ∃ F : V → Fin k → Option (Option V × V),
      (∀ c ∈ tests, F c ≠ fun _ => none) ∧
      (∀ v ∈ U, ∀ w ∈ U, F v ≠ (fun _ => none) → F v = F w → dist v w < t / 2) ∧
      (∀ v ∈ U, ((pos v).filter (fun w => F w ≠ F v)).card ≤ k * (L + ⌊2 * B / t⌋₊)) := by
  classical
  obtain ⟨parts,len,diam,padded⟩ := padding_rounds U.toList tests (by simpa using sub)
    m hm D t ht scale (by simpa using size) k enough
  subst k
  simp only [Finset.mem_toList] at diam
  choose g hits small cost using fun i : Fin parts.length =>
    light_round U tests pos (parts.get i) D t B ht M L sub light
      (diam _ (List.get_mem _ i)) inside budget solve
  refine ⟨fun v i => g i v, ?_, ?_, ?_⟩
  · intro c hc h
    obtain ⟨p,hp,pad⟩ := padded c hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact hits i c hc pad (congrFun h i)
  · intro v hv w hw sel eq
    obtain ⟨i,hi⟩ := Function.ne_iff.mp sel
    exact small i v hv w hw hi (congrFun eq i)
  · intro v hv
    have h := refinement_budget Finset.univ g v (pos v) (L + ⌊2 * B / t⌋₊)
      (fun i _ => cost i v hv)
    rw [Finset.card_univ, Fintype.card_fin] at h
    apply le_trans _ h
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hw,ne⟩ := Finset.mem_filter.mp hw
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact Finset.mem_filter.mpr ⟨hw,i,Finset.mem_univ _,hi⟩

#print axioms local_rounding
end CorrelationClustering.Astra
