import CorrelationClustering.AstraGridRounds
import CorrelationClustering.AstraStep

namespace CorrelationClustering.Astra.Exec
variable {V I : Type*} {vs : List V}

def rep [DecidableEq I] (xs : List V) (key : V → I) (v : V) :=
  (xs.find? (fun x => decide (key x = key v))).getD v

theorem rep_eq [DecidableEq I] (all : ∀ x, x ∈ vs) (key : V → I) (x y : V) :
    rep vs key x = rep vs key y ↔ key x = key y := by
  have found (a : V) : ∃ b, vs.find? (fun z => decide (key z = key a)) = some b := by
    cases e : vs.find? (fun z => decide (key z = key a)) with
    | none => simpa using List.find?_eq_none.mp e a (all a)
    | some b => exact ⟨b,rfl⟩
  have hit (a) : key (rep vs key a) = key a := by
    obtain ⟨b,h⟩ := found a
    rw [rep,h]
    have ok := List.find?_some h
    exact of_decide_eq_true ok
  constructor
  · intro h
    simpa only [hit] using congrArg key h
  · intro h
    obtain ⟨b,e⟩ := found y
    simp [rep,h,e]

variable [DecidableEq V]

def enumerate (xs : List V) (S : Finset V) := xs.filter (fun v => decide (v ∈ S))

theorem enum_eq (all : ∀ x, x ∈ vs) (S : Finset V) : (enumerate vs S).toFinset = S := by
  ext; simp [enumerate,all]

abbrev Pass (V : Type*) := (V → Option V) × Finset V
abbrev Mark (V : Type*) := Option (Option V × V)

/-- Only parts containing certified points need a recursive solution. -/
def mark (U : Finset V) (child : Finset V → V → V) (p : Pass V) :=
  retain p.2 p.1 (fun i =>
    if ∃ c ∈ p.2, p.1 c = i then child (U.filter (fun w => p.1 w = i)) else id)

def lightTests (d : V → V → ℚ) (U : Finset V) (R : ℚ) (M : ℕ) :=
  U.filter (fun v => (U.filter (fun w => d v w ≤ R)).card ≤ M)

def passes (xs : List V) (d : V → V → ℚ) (U : Finset V) (R t : ℚ) (k M : ℕ) :=
  Grid.cover d (enumerate xs U) (2*k) R t k (lightTests d U R M)

def codes (U : Finset V) (child : Finset V → V → V) (ps : List (Pass V)) (v : V) :=
  ps.map (fun p => mark U child p v)

def blank (ps : List (Pass V)) : List (Mark V) := ps.map (fun _ => none)

theorem code_cost (U : Finset V) (child : Finset V → V → V) (ps : List (Pass V))
    (v : V) (N : Finset V) (A : ℕ)
    (bound : ∀ p ∈ ps, (N.filter (fun w => mark U child p w ≠ mark U child p v)).card ≤ A) :
    (N.filter (fun w => codes U child ps w ≠ codes U child ps v)).card ≤ ps.length * A := by
  induction ps with
  | nil => simp [codes]
  | cons p ps ih =>
    rw [List.length_cons,add_mul,one_mul]
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (ih (fun q hq => bound q (List.mem_cons_of_mem _ hq)))
        (bound p List.mem_cons_self)))
    intro w hw
    obtain ⟨hw,ne⟩ := Finset.mem_filter.mp hw
    by_cases h : codes U child ps w = codes U child ps v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,fun e =>
        ne (congrArg₂ List.cons e h)⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,h⟩)

variable [PseudoMetricSpace V] {d : V → V → ℚ}

theorem passes_spec (all : ∀ x, x ∈ vs) (agree : ∀ a b, (d a b : ℝ) = dist a b)
    (U : Finset V) (pos : V → Finset V) (R t : ℚ) (B : ℝ) (k M L : ℕ)
    (hk : 0 < k) (ht : 0 < t) (scale : R = 8 * (↑(2*k : ℕ) : ℚ) * t)
    (size : Real.log U.card ≤ k) (enough : U.card < 2 ^ k)
    (budget : ∀ v, ∑ w ∈ pos v, dist v w ≤ B)
    (child : Finset V → V → V)
    (solve : ∀ P ⊆ U, P.card ≤ M → Solves pos t L P (child P)) :
    let ps := passes vs d U R t k M
    let F := codes U child ps
    (∀ v ∈ U, F v = blank ps → M < (U.filter (fun w => dist v w ≤ R)).card) ∧
    (∀ v ∈ U, ∀ w ∈ U, F v ≠ blank ps → F v = F w → dist v w < (t : ℝ)/2) ∧
    (∀ v ∈ U, (((pos v).filter (· ∈ U)).filter (fun w => F w ≠ F v)).card ≤
      k * (L + ⌊2 * B / (t : ℝ)⌋₊)) := by
  intro ps F
  let T := lightTests d U R M
  have test (c) : c ∈ T ↔ c ∈ U ∧ (U.filter (fun w => dist c w ≤ R)).card ≤ M := by
    have e (w) : d c w ≤ R ↔ dist c w ≤ R := by rw [← agree]; norm_cast
    simp [T,lightTests,e]
  have sub : T ⊆ U := Finset.filter_subset _ _
  have h := Grid.cover_spec agree (enumerate vs U) (2*k) (by omega) R t ht scale
    (by rw [enum_eq all]; push_cast; linarith) k T (by rwa [enum_eq all])
    (lt_of_le_of_lt (Finset.card_le_card sub) enough)
  obtain ⟨len,good,covered⟩ := h
  let N := fun v => (pos v).filter (· ∈ U)
  have one (p : Pass V) (hp : p ∈ ps) :
      (∀ c ∈ p.2, mark U child p c ≠ none) ∧
      (∀ v ∈ U, ∀ w ∈ U, mark U child p v ≠ none → mark U child p v = mark U child p w →
        dist v w < (t : ℝ)/2) ∧
      (∀ v ∈ U, ((N v).filter (fun w => mark U child p w ≠ mark U child p v)).card ≤
        L + ⌊2 * B / (t : ℝ)⌋₊) := by
    obtain ⟨incl,diam,pad⟩ := good p hp
    simp only [enumerate,List.mem_filter,decide_eq_true_eq,all,true_and] at diam
    apply retain_spec U p.2 N p.1 t B (by exact_mod_cast ht) L (incl.trans sub) pad
      (fun _ _ _ hw => (Finset.mem_filter.mp hw).2)
      (fun v _ => le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => dist_nonneg)) (budget v))
    intro i hit
    rw [if_pos hit]
    obtain ⟨c,hc,rfl⟩ := hit
    have small : (U.filter (fun w => p.1 w = p.1 c)).card ≤ M := by
      refine le_trans (Finset.card_le_card ?_) ((test c).mp (incl hc)).2
      intro w hw
      obtain ⟨hw,e⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw,diam c (sub (incl hc)) w hw e.symm⟩
    obtain ⟨a,b⟩ := solve _ (Finset.filter_subset _ _) small
    refine ⟨a,fun v hv => le_trans (Finset.card_le_card ?_) (b v hv)⟩
    intro w hw
    obtain ⟨hw,e⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,e⟩
  refine ⟨?_,?_,?_⟩
  · intro v hv e
    apply lt_of_not_ge
    intro le
    obtain ⟨p,hp,hit⟩ := covered v ((test v).mpr ⟨hv,le⟩)
    exact (one p hp).1 v hit (List.map_inj_left.mp e p hp)
  · intro v hv w hw sel e
    apply by_contra
    intro far
    apply sel
    apply List.map_congr_left
    intro p hp
    exact by_contra fun ne => far ((one p hp).2.1 v hv w hw ne (List.map_inj_left.mp e p hp))
  · intro v hv
    rw [← len]
    exact code_cost U child ps v (N v) _ (fun p hp => (one p hp).2.2 v hv)

#print axioms rep_eq
#print axioms passes_spec
end CorrelationClustering.Astra.Exec
