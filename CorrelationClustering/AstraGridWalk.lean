import CorrelationClustering.AstraLayerWalk
import CorrelationClustering.AstraGridControl
import CorrelationClustering.AstraLightTrace
import CorrelationClustering.AstraRunControl

/- Claude Code, proposal i. Counts are for modeled events. -/

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- The tick indexedPartition's scan returns (0 if none). -/
def partitionTick (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (points : List (Fin n))
    (T : Finset (Fin n)) (L p q r : ℕ) : ℕ :=
  (meterScan (indexedScore xs get points.toFinset T L p q) (ticks r)).1.1.1.getD 0

/-- The centers indexedPartition orders on its own window. -/
def partitionCenters (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (points : List (Fin n))
    (T : Finset (Fin n)) (L p q r : ℕ) : List (Fin n) :=
  let w := indexedWindow xs get points.toFinset (partitionTick xs get points T L p q r) L
  (Ratio.order xs w.1.1 w.1.2 points.length points T).1.1

/-- Control of indexedPartition, read off its own outputs: deduplicating the points, the
indexed search, the window at the returned tick, the order (worst-case rounds), the labels
and the good filter over the actual centers, and assembly. -/
def indexedPartitionControl (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (points : List (Fin n)) (T : Finset (Fin n)) (r L p q : ℕ) : ℕ :=
  (points.length + 1 + (distinctCount points).2) +
    indexedSearchControl xs get points.toFinset T L p q r +
    windowTraceControl xs get points.toFinset (partitionTick xs get points T L p q r) L +
    orderSteps xs.length T.card +
    labelsSteps xs.length (partitionCenters xs get points T L p q r).length +
    goodSteps xs.length T.card (partitionCenters xs get points T L p q r).length + 8

theorem indexedPartitionControl_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (points : List (Fin n)) (T : Finset (Fin n))
    (r L p q H : ℕ) (hn : 16*(xs.length+1) ≤ H) (hr : 8*(r+1) ≤ H)
    (hp : points.length ≤ xs.length) :
    indexedPartitionControl xs get points T r L p q ≤ H^5 := by
  have s := indexedSearchControl_le all get points.toFinset T L p q r H hn hr
  have nb : (neighbors (partitionTick xs get points T L p q r)).2 ≤ 20*r+7 :=
    (neighbors_ticks (indexedScore xs get points.toFinset T L p q) r).2
  have w := windowTraceControl_le all get points.toFinset (partitionTick xs get points T L p q r) L
  have cl : (partitionCenters xs get points T L p q r).length ≤ points.length + points.length := by
    unfold partitionCenters
    exact order_length _ _ _ _ _ _
  have dd := (distinct_spec points).2
  have hT := Ratio.size_bound all T
  have psq := Nat.pow_le_pow_left hp 2
  unfold indexedPartitionControl
  generalize (partitionCenters xs get points T L p q r).length = c at cl ⊢
  generalize windowTraceControl xs get points.toFinset (partitionTick xs get points T L p q r) L = W at w ⊢
  generalize indexedSearchControl xs get points.toFinset T L p q r = Sc at s ⊢
  have big : 16 ≤ H := by omega
  have hX : xs.length ≤ H := by omega
  have hc : c ≤ 2*H := by omega
  have o : orderSteps xs.length T.card ≤ orderSteps H H := by
    unfold orderSteps centerSteps
    gcongr <;> omega
  have l : labelsSteps xs.length c ≤ labelsSteps H (2*H) := by
    unfold labelsSteps
    gcongr
  have g : goodSteps xs.length T.card c ≤ goodSteps H H (2*H) := by
    unfold goodSteps
    gcongr
    omega
  have wc : windowCap xs.length ≤ windowCap H := by
    unfold windowCap selectCap
    gcongr
  have pp : xs.length^2 ≤ H^2 := Nat.pow_le_pow_left hX 2
  have h1 : 16*H ≤ H^2 := by rw [sq]; exact Nat.mul_le_mul_right H big
  have h2 : 16*H^2 ≤ H^3 := by rw [pow_succ' H 2]; exact Nat.mul_le_mul_right _ big
  have h3 : 16*H^3 ≤ H^4 := by rw [pow_succ' H 3]; exact Nat.mul_le_mul_right _ big
  have h4 : 16*H^4 ≤ H^5 := by rw [pow_succ' H 4]; exact Nat.mul_le_mul_right _ big
  have poly : (H + 1 + H^2) + (3*H) + windowCap H + orderSteps H H + labelsSteps H (2*H) +
      goodSteps H H (2*H) + 8 + H^4 ≤ H^5 := by
    unfold windowCap selectCap orderSteps centerSteps labelsSteps goodSteps
    ring_nf
    linarith
  omega

#print axioms indexedPartitionControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- Control of indexedCover along its own passes: enumerate U, one indexed partition, remove its
good set from the tests (a List.diff over the representatives), and assembly. -/
def indexedCoverControl (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n))
    (L k : ℕ) : ℕ → Finset (Fin n) → ℕ
  | 0, _ => 1
  | j+1, T =>
    let p := indexedPartition xs get (enumerate xs U) T (2*k) L 1 2
    (xs.length*(U.card+2)+1) + indexedPartitionControl xs get (enumerate xs U) T (2*k) L 1 2 +
      (p.1.1.1.2.card*(T.card+1)+1) + 4 +
      indexedCoverControl xs get U L k j (T \ p.1.1.1.2)

theorem indexedCoverControl_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n)) (L k j H : ℕ) (T : Finset (Fin n))
    (hn : 16*(xs.length+1) ≤ H) (hk : 16*(k+1) ≤ H) :
    indexedCoverControl xs get U L k j T ≤ j*(2*H^5) + 1 := by
  have hU := Ratio.size_bound all U
  have big : 16 ≤ H := by omega
  have h1 : 16*H ≤ H^2 := by rw [sq]; exact Nat.mul_le_mul_right H big
  have h2 : 16*H^2 ≤ H^3 := by rw [pow_succ' H 2]; exact Nat.mul_le_mul_right _ big
  have h3 : 16*H^3 ≤ H^4 := by rw [pow_succ' H 3]; exact Nat.mul_le_mul_right _ big
  have h4 : 16*H^4 ≤ H^5 := by rw [pow_succ' H 4]; exact Nat.mul_le_mul_right _ big
  induction j generalizing T with
  | zero => simp [indexedCoverControl]
  | succ j ih =>
    have c := indexedPartitionControl_le all get (enumerate xs U) T (2*k) L 1 2 H hn (by omega)
      (List.length_filter_le _ _)
    have t := ih (T \ (indexedPartition xs get (enumerate xs U) T (2*k) L 1 2).1.1.1.2)
    have hT := Ratio.size_bound all T
    have hG := Ratio.size_bound all (indexedPartition xs get (enumerate xs U) T (2*k) L 1 2).1.1.1.2
    have e : xs.length*(U.card+2) ≤ H*H := by apply Nat.mul_le_mul <;> omega
    have f : (indexedPartition xs get (enumerate xs U) T (2*k) L 1 2).1.1.1.2.card*(T.card+1) ≤
        H*H := by apply Nat.mul_le_mul <;> omega
    have q : 2*(H*H) + 6 ≤ H^5 := by nlinarith
    have r : (j+1)*(2*H^5) = j*(2*H^5) + 2*H^5 := by ring
    simp only [indexedCoverControl]
    rw [r]
    omega

#print axioms indexedCoverControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- Control of indexedGrid read off its own outputs: list S, the first indexed partition,
deduplicate the points twice (for the tests and for U), remove the covered points, the
instrumented light pass on the actual U, the indexed cover passes from indexedLight's own set,
and assembly. -/
def indexedGridControl (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u L k M : ℕ) : ℕ :=
  let pts := enumerate xs S
  let p := indexedPartition xs get pts pts.toFinset m u k m
  let U := pts.toFinset \ p.1.1.1.2
  let t := lightTrace xs get U (256*u) M
  (xs.length*(S.card+2)+1) + indexedPartitionControl xs get pts pts.toFinset m u k m +
    2*(pts.length + 1 + (distinctCount pts).2) + (p.1.1.1.2.card*(pts.toFinset.card+1)+1) +
    t.2 + indexedCoverControl xs get U L k k (indexedLight xs get U (256*u) M).1 + 8

theorem indexedGridControl_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M H : ℕ)
    (hn : 16*(xs.length+1) ≤ H) (hm : 16*(m+1) ≤ H) (hk : 16*(k+1) ≤ H) :
    indexedGridControl xs get S m u L k M ≤ H^6 := by
  have pl : (enumerate xs S).length ≤ xs.length := List.length_filter_le _ _
  have c := indexedPartitionControl_le all get (enumerate xs S) (enumerate xs S).toFinset m u k m H
    hn (by omega) pl
  have hS := Ratio.size_bound all S
  have hP := Ratio.size_bound all (enumerate xs S).toFinset
  have hG := Ratio.size_bound all
    (indexedPartition xs get (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2
  have hV := Ratio.size_bound all ((enumerate xs S).toFinset \
    (indexedPartition xs get (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2)
  have lt := lightTrace_le xs get ((enumerate xs S).toFinset \
    (indexedPartition xs get (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2) (256*u) M
  have lc := lightCap_le xs.length ((enumerate xs S).toFinset \
    (indexedPartition xs get (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2).card
  have cv := indexedCoverControl_le all get ((enumerate xs S).toFinset \
    (indexedPartition xs get (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2) L k k H
    (indexedLight xs get ((enumerate xs S).toFinset \
      (indexedPartition xs get (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2)
      (256*u) M).1 hn hk
  have dd := (distinct_spec (enumerate xs S)).2
  have sq0 := Nat.pow_le_pow_left pl 2
  unfold indexedGridControl
  dsimp only
  generalize (indexedPartition xs get (enumerate xs S) (enumerate xs S).toFinset m u k m).1.1.1.2
    = G at hG hV lt lc cv c ⊢
  generalize indexedCoverControl xs get ((enumerate xs S).toFinset \ G) L k k _ = C at cv ⊢
  generalize (lightTrace xs get ((enumerate xs S).toFinset \ G) (256*u) M).2 = Lt at lt ⊢
  have big : 16 ≤ H := by omega
  have hX : xs.length ≤ H := by omega
  have cube : 12*(xs.length + ((enumerate xs S).toFinset \ G).card + 2)^3 ≤ 12*(3*H)^3 := by
    gcongr
    omega
  have a : xs.length*(S.card+2) ≤ H*(H+2) := by
    gcongr
    omega
  have b : G.card*((enumerate xs S).toFinset.card+1) ≤ H*(H+1) := by gcongr <;> omega
  have p2 : xs.length^2 ≤ H^2 := Nat.pow_le_pow_left hX 2
  have kk : 8*(k*(2*H^5)) ≤ H*H^5 := by
    have : 16*k ≤ H := by omega
    have := Nat.mul_le_mul_right (H^5) this
    calc 8*(k*(2*H^5)) = 16*k*H^5 := by ring
      _ ≤ H*H^5 := this
  have h1 : 16*H ≤ H^2 := by rw [sq]; exact Nat.mul_le_mul_right H big
  have h2 : 16*H^2 ≤ H^3 := by rw [pow_succ' H 2]; exact Nat.mul_le_mul_right _ big
  have h3 : 16*H^3 ≤ H^4 := by rw [pow_succ' H 3]; exact Nat.mul_le_mul_right _ big
  have h4 : 16*H^4 ≤ H^5 := by rw [pow_succ' H 4]; exact Nat.mul_le_mul_right _ big
  have h5 : 16*H^5 ≤ H^6 := by rw [pow_succ' H 5]; exact Nat.mul_le_mul_right _ big
  have poly : 8*(H*(H+2) + 1 + 2*(H + 1 + H^2) + (H*(H+1)+1) + 12*(3*H)^3 + H^5 + 9) ≤ 7*H^6 := by
    ring_nf
    linarith
  have e : H*H^5 = H^6 := by ring
  omega

#print axioms indexedGridControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- labelTable on attach after the hit pass: the entry list, the tabulated table, and per vertex
two key evaluations that each rebuild the image of the hit set. -/
def attachSteps (N : ℕ) := 5*(N+1) + 2*N*((N+1)^2 + 2*(N+1) + 3) + 4

/-- A layer's control after its grid, on the layer's own U, pass count, heavy set and packing:
the jobs table, the heavy filter, listing the heavy set, the instrumented packing, listing the
packing and, when it branches, the indexed tree, the split labels, the instrumented hit pass and
labelTable on attach. -/
def layerParts (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S U Hs Q : Finset (Fin n))
    (u np : ℕ) : ℕ :=
  jobsSteps xs.length np + heavySteps xs.length np + (xs.length*(Hs.card+2)+1) +
    (packTrace xs get u (enumerate xs Hs)).2 +
    ((xs.length*(Q.card+3)+1) +
      (if 1 < Q.card then indexedTreeSteps xs get (enumerate xs Q) else 0) + 4) +
    labelSteps xs.length np + (joinTrace xs get S U u).2 + attachSteps xs.length + 8

theorem layerParts_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (get : Fin n → Fin n → ℚ × ℕ)
    (S U Hs Q : Finset (Fin n)) (u np H : ℕ) (hn : 16*(xs.length+1) ≤ H) (hp : np ≤ H) :
    layerParts xs get S U Hs Q u np ≤ H^5 := by
  have hH := Ratio.size_bound all Hs
  have hQ := Ratio.size_bound all Q
  have pk := packTrace_le all get u (enumerate xs Hs)
  have pl : (enumerate xs Hs).length ≤ xs.length := List.length_filter_le _ _
  have jt := joinTrace_le all get S U u
  have tr : (if 1 < Q.card then indexedTreeSteps xs get (enumerate xs Q) else 0) ≤
      20*(xs.length+1)^4 := by
    split_ifs
    · exact indexedTreeSteps_le all get _ (List.length_filter_le _ _)
    · exact Nat.zero_le _
  have big : 16 ≤ H := by omega
  have hX : xs.length ≤ H := by omega
  have hHs : Hs.card ≤ H := by omega
  have hQs : Q.card ≤ H := by omega
  have pH : (enumerate xs Hs).length ≤ H := by omega
  have t4 : 20*(xs.length+1)^4 ≤ H^4 := by
    have a : (16*(xs.length+1))^4 ≤ H^4 := Nat.pow_le_pow_left hn 4
    have b : (16*(xs.length+1))^4 = 65536*(xs.length+1)^4 := by ring
    omega
  have j1 : jobsSteps xs.length np ≤ jobsSteps H H := by
    unfold jobsSteps
    gcongr
  have j2 : heavySteps xs.length np ≤ heavySteps H H := by
    unfold heavySteps
    gcongr
  have j4 : labelSteps xs.length np ≤ labelSteps H H := by
    unfold labelSteps
    gcongr
  have j5 : joinCap xs.length ≤ joinCap H := by
    unfold joinCap selectCap
    gcongr
  have j6 : attachSteps xs.length ≤ attachSteps H := by
    unfold attachSteps
    gcongr
  have j7 : (enumerate xs Hs).length * (selectCap xs.length xs.length + xs.length + 6) ≤
      H * (selectCap H H + H + 6) := by
    unfold selectCap
    gcongr
  have j8 : xs.length*(Hs.card+2) ≤ H*(H+2) := by gcongr
  have j9 : xs.length*(Q.card+3) ≤ H*(H+3) := by gcongr
  have h1 : 16*H ≤ H^2 := by rw [sq]; exact Nat.mul_le_mul_right H big
  have h2 : 16*H^2 ≤ H^3 := by rw [pow_succ' H 2]; exact Nat.mul_le_mul_right _ big
  have h3 : 16*H^3 ≤ H^4 := by rw [pow_succ' H 3]; exact Nat.mul_le_mul_right _ big
  have h4 : 16*H^4 ≤ H^5 := by rw [pow_succ' H 4]; exact Nat.mul_le_mul_right _ big
  have poly : jobsSteps H H + heavySteps H H + (H*(H+2)+1) + (H*(selectCap H H + H + 6)+1) +
      (H*(H+3)+1 + H^4 + 4) + labelSteps H H + joinCap H + attachSteps H + 8 ≤ H^5 := by
    unfold jobsSteps heavySteps labelSteps joinCap selectCap attachSteps
    ring_nf
    linarith
  unfold layerParts
  omega

#print axioms layerParts_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- Control of one indexedLayer, excluding its child and next calls, read off the layer's own
indexed outputs: the indexed grid, then the parts after it on the grid's U and passes, the
heavy set runJobs leaves, and indexedPack's packing of it. -/
def indexedLayerControl (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u L k M : ℕ) (child : Finset (Fin n) → Result (Fin n)) : ℕ :=
  let grid := indexedGrid xs get S m u L k M
  let U := grid.1.1.1.1.2
  let ps := grid.1.1.1.2
  let tab := runJobs xs U ps child
  let Hs := U.filter (fun v => tab.1 v = blank ps)
  indexedGridControl xs get S m u L k M +
    layerParts xs get S U Hs (indexedPack xs get u (enumerate xs Hs)).1.1 u ps.length

theorem indexedLayerControl_le {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M H : ℕ)
    (child : Finset (Fin n) → Result (Fin n))
    (hn : 16*(xs.length+1) ≤ H) (hm : 16*(m+1) ≤ H) (hk : 16*(k+1) ≤ H) :
    indexedLayerControl xs get S m u L k M child ≤ H^7 := by
  have gc := indexedGridControl_le all get S m u L k M H hn hm hk
  have cl : ∀ (U : Finset (Fin n)) (j : ℕ) (T : Finset (Fin n)),
      (indexedCover xs get U L k j T).1.1.1.length = j := by
    intro U j
    induction j with
    | zero => intro T; simp [indexedCover]
    | succ j ih => intro T; simp [indexedCover,ih]
  have hps : (indexedGrid xs get S m u L k M).1.1.1.2.length = k := by
    simp only [indexedGrid]
    exact cl _ _ _
  have big : 16 ≤ H := by omega
  have h6 : 16*H^6 ≤ H^7 := by rw [pow_succ' H 6]; exact Nat.mul_le_mul_right _ big
  have h5 : H^5 ≤ H^6 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold indexedLayerControl
  dsimp only
  refine (Nat.add_le_add gc (layerParts_le all get S _ _ _ u _ H hn ?_)).trans ?_
  · rw [hps]
    omega
  · omega

#print axioms indexedLayerControl_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

/-- One indexed layer's control is at most the square of the reserve that indexedExecute's fee
prepays for that layer, whatever its unit count g. -/
theorem indexedLayerControl_fee {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (d : Fin n → Fin n → ℚ) (S : Finset (Fin n))
    (m u L k M Z g : ℕ) (child : Finset (Fin n) → Result (Fin n)) :
    indexedLayerControl xs get S m u L k M child ≤ (reserve xs.length g (room xs d m k Z))^2 := by
  obtain ⟨hn,hm,hk,-,-,-⟩ := room_bounds xs d m k Z
  have a := indexedLayerControl_le all get S m u L k M (room xs d m k Z) child hn hm hk
  refine a.trans ?_
  unfold reserve
  generalize room xs d m k Z = H at hn a ⊢
  calc H^7 ≤ H^12 := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (H^6)^2 := by ring
    _ ≤ (H^6 + (g+xs.length*xs.length)*H^4)^2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2

#print axioms indexedLayerControl_fee
end CorrelationClustering.Astra.Exec.Bits.Radial
