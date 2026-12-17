import CorrelationClustering.AstraTraceControl

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- Steps of meterBall with |xs| = n and |U| = u: list U with a membership walk per vertex,
build the rows, filter, project, deduplicate into a Finset and sum the charges. -/
def ballSteps (n u : ℕ) := (n*(u+3)+1) + 5*(u+1) + (u+1)^2

/-- Steps of meterWindow: two memo tables over xs (rows, keys and sum, 4(n+1) each), one
ball per vertex for each table, and the difference outer \ low (u·(u+1)) per vertex. -/
def windowSteps (n u : ℕ) := 8*(n+1) + n*ballSteps n u + n*(ballSteps n u + u*(u+1))

/-- Steps of one center test beyond its charged check: list T, map the deltas, and per
test two membership walks and two cardinalities. -/
def centerSteps (n t : ℕ) := (n*(t+3)+1) + (t+1) + t*(4*(n+1)+2)

/-- Steps of Ratio.order with fuel and candidates at most n: per round a scan with one
center test per candidate, erasing the chosen center, and filtering T with a membership
walk per test. -/
def orderSteps (n t : ℕ) := n*(n*(centerSteps n t + 1) + 1 + (n+1) + (t*(n+2)+1)) + 1

/-- Steps of meterLabels with at most c centers: one first-center scan per vertex and the
memo table. -/
def labelsSteps (n c : ℕ) := n*(c+1) + 4*(n+1)

/-- Steps of the good filter: per test, fails walks at most c centers with two membership
walks each. -/
def goodSteps (n t c : ℕ) := t*(c*(2*(n+1)+1) + 2) + 1

/-- Control of meterPartition: the executed search, the window, the order, the labels and
the good filter (centers bounded by the points), deduplicating the points, and assembly. -/
def partitionControl (xs : List V) (d : V → V → ℚ) (points : List V) (T : Finset V)
    (r L p q : ℕ) : ℕ :=
  searchControl xs d points.toFinset T L p q r + windowSteps xs.length points.toFinset.card +
    orderSteps xs.length T.card + labelsSteps xs.length points.length +
    goodSteps xs.length T.card points.length + (points.length+1)^2 + 8

theorem partitionControl_le {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ)
    (points : List V) (T : Finset V) (m k Z r L p q : ℕ) (hr : r ≤ m ∨ r ≤ 2*k)
    (hp : points.length ≤ xs.length) :
    partitionControl xs d points T r L p q ≤ (room xs d m k Z)^5 := by
  obtain ⟨hn,-,-,-,-,-⟩ := room_bounds xs d m k Z
  have s := searchControl_le all d points.toFinset T m k Z L p q r hr
  have hU0 := List.toFinset_card_le points
  have hT0 := Ratio.size_bound all T
  unfold partitionControl
  generalize room xs d m k Z = H at hn s ⊢
  have big : 16 ≤ H := by omega
  have w : windowSteps xs.length points.toFinset.card ≤ windowSteps H H := by
    unfold windowSteps ballSteps
    gcongr <;> omega
  have o : orderSteps xs.length T.card ≤ orderSteps H H := by
    unfold orderSteps centerSteps
    gcongr <;> omega
  have l : labelsSteps xs.length points.length ≤ labelsSteps H H := by
    unfold labelsSteps
    gcongr <;> omega
  have g : goodSteps xs.length T.card points.length ≤ goodSteps H H H := by
    unfold goodSteps
    gcongr <;> omega
  have pp : (points.length+1)^2 ≤ (H+1)^2 := by gcongr; omega
  have h1 : 16*H ≤ H^2 := by rw [pow_succ H 1]; simpa [mul_comm] using Nat.mul_le_mul_right (H) big
  have h2 : 16*H^2 ≤ H^3 := by rw [pow_succ H 2]; simpa [mul_comm] using Nat.mul_le_mul_right (H^2) big
  have h3 : 16*H^3 ≤ H^4 := by rw [pow_succ H 3]; simpa [mul_comm] using Nat.mul_le_mul_right (H^3) big
  have h4 : 16*H^4 ≤ H^5 := by rw [pow_succ H 4]; simpa [mul_comm] using Nat.mul_le_mul_right (H^4) big
  have poly : windowSteps H H + orderSteps H H + labelsSteps H H + goodSteps H H H +
      (H+1)^2 + 8 + H^4 ≤ H^5 := by
    unfold windowSteps ballSteps orderSteps centerSteps labelsSteps goodSteps
    linarith only [big,h1,h2,h3,h4]
  omega

#print axioms partitionControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- Control of meterCover: per pass, list U, run one partition, remove the covered tests
(a membership walk of the covered set per test) and assemble the pass. -/
def coverControl (xs : List V) (d : V → V → ℚ) (U : Finset V) (L k : ℕ) :
    ℕ → Finset V → ℕ
  | 0, _ => 1
  | j+1, T =>
    let p := meterPartition xs d (enumerate xs U) T (2*k) L 1 2
    (xs.length*(U.card+3)+1) + partitionControl xs d (enumerate xs U) T (2*k) L 1 2 +
      T.card*(p.1.1.1.2.card+1) + 4 + coverControl xs d U L k j (T \ p.1.1.1.2)

theorem coverControl_le {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ) (U : Finset V)
    (m k Z L j : ℕ) (T : Finset V) :
    coverControl xs d U L k j T ≤ j*(2*(room xs d m k Z)^5) + 1 := by
  obtain ⟨hn,-,-,-,-,-⟩ := room_bounds xs d m k Z
  have hU := Ratio.size_bound all U
  have big : 16 ≤ room xs d m k Z := by omega
  have h1 : 16*room xs d m k Z ≤ (room xs d m k Z)^2 := by nlinarith
  have h2 : 16*(room xs d m k Z)^2 ≤ (room xs d m k Z)^3 := by nlinarith
  have h3 : 16*(room xs d m k Z)^3 ≤ (room xs d m k Z)^4 := by nlinarith
  have h4 : 16*(room xs d m k Z)^4 ≤ (room xs d m k Z)^5 := by nlinarith
  induction j generalizing T with
  | zero => simp [coverControl]
  | succ j ih =>
    have c := partitionControl_le all d (enumerate xs U) T m k Z (2*k) L 1 2 (Or.inr le_rfl)
      (List.length_filter_le _ _)
    have t := ih (T \ (meterPartition xs d (enumerate xs U) T (2*k) L 1 2).1.1.1.2)
    have hT := Ratio.size_bound all T
    have hG := Ratio.size_bound all (meterPartition xs d (enumerate xs U) T (2*k) L 1 2).1.1.1.2
    have e : xs.length*(U.card+3) ≤ (room xs d m k Z)*(room xs d m k Z) := by
      apply Nat.mul_le_mul <;> omega
    have f : T.card*((meterPartition xs d (enumerate xs U) T (2*k) L 1 2).1.1.1.2.card+1) ≤
        (room xs d m k Z)*(room xs d m k Z) := by
      apply Nat.mul_le_mul <;> omega
    have q : 2*(room xs d m k Z * room xs d m k Z) + 5 ≤ (room xs d m k Z)^5 := by nlinarith
    have r : (j+1)*(2*(room xs d m k Z)^5) = j*(2*(room xs d m k Z)^5) + 2*(room xs d m k Z)^5 := by
      ring
    simp only [coverControl]
    rw [r]
    omega

#print axioms coverControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

/-- Steps of meterLight on u vertices: meterSelect lists U, builds, filters, projects,
deduplicates and sums its rows; each row runs meterCount (list U, map, sum) and one
threshold comparison. -/
def lightSteps (n u : ℕ) :=
  (n*(u+3)+1) + 5*(u+1) + (u+1)^2 + u*((n*(u+3)+1) + 2*(u+1) + 1)

/-- Control of meterGrid: list S, the first partition, deduplicate the points and remove
the covered tests, the light pass, the cover passes, and assembly. -/
def gridControl (xs : List V) (d : V → V → ℚ) (S : Finset V) (m u L k M : ℕ) : ℕ :=
  let pts := enumerate xs S
  let p := meterPartition xs d pts pts.toFinset m u k m
  let U := pts.toFinset \ p.1.1.1.2
  let t := meterLight xs d U (256*u) M
  (xs.length*(S.card+3)+1) + partitionControl xs d pts pts.toFinset m u k m +
    ((pts.length+1)^2 + pts.length*(p.1.1.1.2.card+1) + 1) + lightSteps xs.length U.card +
    coverControl xs d U L k k t.1 + 8

theorem gridControl_le {xs : List V} (all : ∀ i, i ∈ xs) (d : V → V → ℚ) (S : Finset V)
    (m u L k M Z : ℕ) :
    gridControl xs d S m u L k M ≤ (room xs d m k Z)^6 := by
  obtain ⟨hn,hm,hk,-,-,-⟩ := room_bounds xs d m k Z
  have pl : (enumerate xs S).length ≤ xs.length := List.length_filter_le _ _
  have c := partitionControl_le all d (enumerate xs S) (enumerate xs S).toFinset m k Z m u k m
    (Or.inl le_rfl) pl
  have hS := Ratio.size_bound all S
  have hG := Ratio.size_bound all
    (meterPartition xs d (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2
  have hV := Ratio.size_bound all ((enumerate xs S).toFinset \
    (meterPartition xs d (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2)
  have cv := coverControl_le all d ((enumerate xs S).toFinset \
    (meterPartition xs d (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2) m k Z L k
    (meterLight xs d ((enumerate xs S).toFinset \
      (meterPartition xs d (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2)
      (256*u) M).1
  unfold gridControl
  dsimp only
  generalize (meterPartition xs d (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2
    = G at hG hV cv c ⊢
  generalize coverControl xs d ((enumerate xs S).toFinset \ G) L k k _ = C at cv ⊢
  generalize room xs d m k Z = H at hn hm hk c cv ⊢
  have big : 16 ≤ H := by omega
  have l : lightSteps xs.length ((enumerate xs S).toFinset \ G).card ≤ lightSteps H H := by
    unfold lightSteps
    gcongr <;> omega
  have a : xs.length*(S.card+3) ≤ H*H := by apply Nat.mul_le_mul <;> omega
  have b : (enumerate xs S).length*(G.card+1) ≤ H*H := by apply Nat.mul_le_mul <;> omega
  have sq : ((enumerate xs S).length+1)^2 ≤ (H+1)^2 := by gcongr; omega
  have kk := Nat.mul_le_mul_right (H^5) (show 2*k+4 ≤ H by omega)
  have h1 : 16*H ≤ H^2 := by rw [pow_succ H 1]; simpa [mul_comm] using Nat.mul_le_mul_right (H) big
  have h2 : 16*H^2 ≤ H^3 := by rw [pow_succ H 2]; simpa [mul_comm] using Nat.mul_le_mul_right (H^2) big
  have h3 : 16*H^3 ≤ H^4 := by rw [pow_succ H 3]; simpa [mul_comm] using Nat.mul_le_mul_right (H^3) big
  have h4 : 16*H^4 ≤ H^5 := by rw [pow_succ H 4]; simpa [mul_comm] using Nat.mul_le_mul_right (H^4) big
  have poly : H*H + 1 + (H+1)^2 + H*H + 1 + lightSteps H H + 8 + H^5 + 1 + 2*H^5 ≤ 2*H^5 + H^5*1 + H^5 := by
    unfold lightSteps
    linarith only [big,h1,h2,h3,h4]
  linarith only [a,b,sq,l,c,cv,kk,poly]

#print axioms gridControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial
