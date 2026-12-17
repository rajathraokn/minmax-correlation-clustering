import CorrelationClustering.AstraCache

namespace CorrelationClustering.Astra.Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- Count only the tested prefix, including the first successful test. -/
def probe (p : V → Bool) : List V → Option V × ℕ
  | [] => (none,0)
  | x :: xs =>
    if p x then (some x,1) else
      let tail := probe p xs
      (tail.1,tail.2+1)

omit [DecidableEq V] in
theorem probe_spec (p : V → Bool) (xs : List V) :
    (probe p xs).1 = xs.find? p ∧ (probe p xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [probe]
  | cons x xs ih =>
    cases h : p x <;> simp [probe,h,ih.1,ih.2]

/-- Count candidate-test pairs in the center ordering. All ball sets
are precomputed, including the bad rings used by revealDelta. -/
def centers (bad outer : V → Finset V) : ℕ → List V → Finset V → List V × ℕ
  | 0, rest, _ => (rest,0)
  | k+1, rest, T =>
    let seen := probe (fun c => decide (∑ x ∈ T, revealDelta (bad x) (outer x) c ≤ 0)) rest
    let used := seen.2 * T.card
    match seen.1 with
    | none => (rest,used)
    | some c =>
      let tail := centers bad outer k (rest.erase c) (T.filter fun x => c ∉ outer x)
      (c :: tail.1,used + tail.2)

theorem centers_spec (bad outer : V → Finset V) (k : ℕ) (rest : List V) (T : Finset V) :
    (centers bad outer k rest T).1 = orderLoop bad outer k rest T ∧
    (centers bad outer k rest T).2 ≤ k * (rest.length * T.card) := by
  induction k generalizing rest T with
  | zero => simp [centers,orderLoop]
  | succ k ih =>
    let p := fun c => decide (∑ x ∈ T, revealDelta (bad x) (outer x) c ≤ 0)
    have h := probe_spec p rest
    have le := Nat.mul_le_mul_right T.card h.2
    rw [centers,orderLoop,nextCenter,Nat.succ_mul,add_comm (k*_)]
    rw [← h.1]
    cases (probe p rest).1 with
    | none => exact ⟨rfl,le.trans (Nat.le_add_right _ _)⟩
    | some c =>
      obtain ⟨eq,bound⟩ := ih (rest.erase c) (T.filter fun x => c ∉ outer x)
      exact ⟨congrArg (c :: ·) eq,Nat.add_le_add le (bound.trans
        (Nat.mul_le_mul_left k (Nat.mul_le_mul List.erase_sublist.length_le
          (Finset.card_le_card (Finset.filter_subset _ _)))))⟩

/-- Cache the final balls and the labels once. Charge two ball scans for
each radius-test pair, two more per vertex for the final radii, and one
center scan per stored label. Center-order increments are counted separately
from matrix accesses and included in the sum. -/
def partitionTable (xs : List V) (d : V → V → ℚ) (points : List V) (T : Finset V)
    (m : ℕ) (D t rate : ℚ) : Pass V × ℕ :=
  let U := points.toFinset
  let search := probe (Grid.passes d U T D t rate) ((List.range m).map (Grid.mid D t))
  let r := search.1.getD 0
  let outer := memo xs (Grid.ball d U (r+t)) (fun _ => ∅)
  let bad := memo xs (fun x => outer x \ Grid.ball d U (r-t) x) (fun _ => ∅)
  let cs := centers bad outer points.length points T
  let labels := memo xs (fun x => firstCenter (fun y => decide (d y x ≤ r)) cs.1) (fun _ => none)
  let good := T.filter (fun x => fails (bad x) (outer x) cs.1 = 0)
  let accesses := search.2 * (T.card * (2*U.card)) + xs.length * (2*U.card + cs.1.length)
  ((labels,good),accesses + cs.2)

def partitionCap (n m : ℕ) := m * (n * (2*n)) + n * (2*n+n) + n * (n*n)

theorem partitionTable_spec (all : ∀ x, x ∈ vs) (d : V → V → ℚ) (points : List V)
    (short : points.length ≤ vs.length) (T : Finset V) (m : ℕ) (D t rate : ℚ) :
    (partitionTable vs d points T m D t rate).1 = Grid.partition d points T m D t rate ∧
    (partitionTable vs d points T m D t rate).2 ≤ partitionCap vs.length m := by
  let U := points.toFinset
  let p := Grid.passes d U T D t rate
  let xs := (List.range m).map (Grid.mid D t)
  have h := probe_spec p xs
  have tests : T.card ≤ vs.length :=
    (Finset.card_le_card (show T ⊆ vs.toFinset from fun x _ =>
      List.mem_toFinset.mpr (all x))).trans (List.toFinset_card_le _)
  have u := (List.toFinset_card_le points).trans short
  have depth : (probe p xs).2 ≤ m := h.2.trans (by simp [xs])
  have b (bad outer : V → Finset V) := centers_spec bad outer points.length points T
  have len (bad outer : V → Finset V) :
      (centers bad outer points.length points T).1.length ≤ vs.length := by
    rw [(b bad outer).1,(orderLoop_perm bad outer points.length points T).length_eq]
    exact short
  constructor
  · have rad : (probe p xs).1.getD 0 = Grid.radius d U T m D t rate := by rw [h.1]; rfl
    dsimp only [p,xs,U] at rad
    simp only [partitionTable,memo_eq all,rad,fun bad outer => (b bad outer).1]
    rfl
  · apply Nat.add_le_add
    · exact Nat.add_le_add (Nat.mul_le_mul depth (Nat.mul_le_mul tests (Nat.mul_le_mul_left 2 u)))
        (Nat.mul_le_mul_left vs.length (Nat.add_le_add (Nat.mul_le_mul_left 2 u) (len _ _)))
    · exact (b _ _).2.trans (Nat.mul_le_mul short (Nat.mul_le_mul short tests))

def passTables (xs : List V) (d : V → V → ℚ) (U : Finset V) (R t : ℚ) (k : ℕ) :
    ℕ → Finset V → List (Pass V) × ℕ
  | 0, _ => ([],0)
  | j+1, T =>
    let p := partitionTable xs d (enumerate xs U) T (2*k) R t (1/2)
    let rest := passTables xs d U R t k j (T \ p.1.2)
    (p.1 :: rest.1,p.2 + rest.2)

theorem passTables_spec (all : ∀ x, x ∈ vs) (d : V → V → ℚ) (U : Finset V) (R t : ℚ)
    (k j : ℕ) (T : Finset V) :
    (passTables vs d U R t k j T).1 = Grid.cover d (enumerate vs U) (2*k) R t j T ∧
    (passTables vs d U R t k j T).2 ≤ j * partitionCap vs.length (2*k) := by
  induction j generalizing T with
  | zero => simp [passTables,Grid.cover]
  | succ j ih =>
    obtain ⟨eq,le⟩ := partitionTable_spec all d (enumerate vs U)
      (List.length_filter_le _ _) T (2*k) R t (1/2)
    rw [passTables,Grid.cover,Nat.succ_mul j,add_comm (j * _)]
    simp only [eq]
    exact ⟨congrArg (List.cons _) (ih _).1,Nat.add_le_add le (ih _).2⟩

def grids (xs : List V) (d : V → V → ℚ) (S : Finset V) (D μ R t : ℚ) (k M : ℕ) :=
  let points := enumerate xs S
  let m := ⌊D / (32*μ)⌋₊
  let p := partitionTable xs d points points.toFinset m (8*m*μ) μ (k/m)
  let U := points.toFinset \ p.1.2
  let ps := passTables xs d U R t k k (lightTests d U R M)
  (((p.1.1,U),ps.1),p.2+ps.2)

def gridCap (n k m : ℕ) := partitionCap n m + k * partitionCap n (2*k)

theorem grids_spec (all : ∀ x, x ∈ vs) (d : V → V → ℚ) (S : Finset V)
    (D μ R t : ℚ) (k M : ℕ) :
    let out := Grid.outer d (enumerate vs S) k D μ
    (grids vs d S D μ R t k M).1 = (out,passes vs d out.2 R t k M) ∧
    (grids vs d S D μ R t k M).2 ≤ gridCap vs.length k ⌊D / (32*μ)⌋₊ := by
  let p := enumerate vs S
  let m := ⌊D / (32*μ)⌋₊
  obtain ⟨eq,le⟩ := partitionTable_spec all d p (List.length_filter_le _ _) p.toFinset m
    (8*m*μ) μ (k/m)
  constructor
  · dsimp only [p,m] at eq
    simp only [grids,eq,fun U T => (passTables_spec all d U R t k k T).1]
    rfl
  · exact Nat.add_le_add le (passTables_spec all d _ R t k k _).2

#print axioms centers_spec
#print axioms partitionTable_spec
#print axioms grids_spec
end CorrelationClustering.Astra.Exec
