import CorrelationClustering.AstraSearch
import CorrelationClustering.AstraGap

namespace CorrelationClustering.Astra.LP
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- The generated inequalities describe precisely the relaxation on
the histories used by the depth-r proof. -/
theorem encode_iff (G : SignedGraph V) (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (w : Col V → ℝ) (B r : ℕ) :
    Holds w (rows vs G.pos G.neg B r) ↔
      ∃ J, Realizes J w r ∧ Relaxation G J B r := by
  rw [rows_iff w all nd,realizes_iff]
  constructor
  · rintro ⟨J,eq,valid,up,neg⟩
    exact ⟨J,eq,valid,up,neg⟩
  · rintro ⟨J,eq,h⟩
    exact ⟨J,eq,h.valid,h.upper,h.negative⟩

theorem check_relaxation (G : SignedGraph V) (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (w : Col V → ℚ) (B r : ℕ) :
    check w (rows vs G.pos G.neg B r) = true ↔
      ∃ J, Realizes J (fun c => w c) r ∧ Relaxation G J B r :=
  (check_iff _ _).trans (encode_iff G all nd _ B r)

/-- Integral partitions give rational witnesses directly. The search
guarantee does not require a separate real-to-rational existence theorem. -/
theorem partition_witness (G : SignedGraph V) (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (q : V → V) (B r : ℕ) (budget : G.Budget q B) :
    ∃ w, check w (rows vs G.pos G.neg B r) = true := by
  classical
  let w : Col V → ℚ := fun ⟨h,a,b,c,d⟩ =>
    if occurs q h ∧ q a ≠ q b ∧ q c ≠ q d then 1 else 0
  refine ⟨w,(check_relaxation G all nd w B r).mpr ⟨integral q,?_,integral_feasible G q B r budget⟩⟩
  intro h _ a b c d
  simp [integral,w,apply_ite]

variable [Fintype V]

/-- End-to-end interface for the LP stage. The solver is an explicit
parameter. The search returns a budget and the checked array at that
budget is the one used by the rounding theorem. -/
theorem search_rounding (G : SignedGraph V) (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (solver : Solver V) (complete : Complete solver) (ε : ℝ) (he : 0 < ε) :
    let r := ⌈4/ε⌉₊
    ∃ B ≤ vs.length, search solver vs G.pos G.neg r = some B ∧
      (∀ q : V → V, B ≤ G.maxCost q) ∧
      (∃ J, Realizes J (fun c => solver (rows vs G.pos G.neg B r) c) r ∧ Relaxation G J B r) ∧
      (∃ g : V → V, (G.maxCost g : ℝ) ≤ factor ε * (Fintype.card V : ℝ)^ε * B) := by
  intro r
  have length : vs.length = Fintype.card V := by
    have e : vs.toFinset = Finset.univ := by ext; simp [all]
    rw [← List.toFinset_card_of_nodup nd,e,Finset.card_univ]
  have cap (q : V → V) : G.maxCost q ≤ vs.length := by
    rw [length]
    exact (G.maxCost_le_card_sub_one q).trans (Nat.sub_le _ _)
  have feasible (q : V → V) := partition_witness G all nd q (G.maxCost q) r
    ((G.budget_iff_maxCost_le q _).mpr le_rfl)
  obtain ⟨B,hB,run,ok,minimal⟩ := search_spec complete vs G.pos G.neg r
    ⟨G.maxCost id,cap id,feasible id⟩
  obtain ⟨J,eq,h⟩ := (check_relaxation G all nd (solver (rows vs G.pos G.neg B r)) B r).mp ok
  refine ⟨B,hB,run,?_,⟨J,eq,h⟩,round_relaxation G ε he J B h⟩
  intro q
  obtain ⟨w,good⟩ := feasible q
  exact minimal _ (cap q) w good

#print axioms encode_iff
#print axioms partition_witness
#print axioms search_rounding
end CorrelationClustering.Astra.LP
