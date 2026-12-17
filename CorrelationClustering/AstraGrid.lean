import CorrelationClustering.AstraHalf

namespace CorrelationClustering.Astra.Grid
variable {V : Type*} [DecidableEq V]

def mid (D t : ℚ) (i : ℕ) := D/4 + 2*i*t + t

def ball (d : V → V → ℚ) (U : Finset V) (r : ℚ) (x : V) :=
  U.filter (fun y => d y x ≤ r)

def score (d : V → V → ℚ) (U T : Finset V) (r t : ℚ) :=
  ∑ x ∈ T, (1 - (ball d U (r-t) x).card / ((ball d U (r+t) x).card : ℚ))

def passes (d : V → V → ℚ) (U T : Finset V) (D t rate r : ℚ) :=
  decide (D/4 ≤ r ∧ r ≤ D/2 ∧ score d U T r t ≤ T.card * rate)

/-- Test exactly the grid used in the logarithmic averaging proof. -/
def radius (d : V → V → ℚ) (U T : Finset V) (m : ℕ) (D t rate : ℚ) :=
  (((List.range m).map (mid D t)).find? (passes d U T D t rate)).getD 0

/-- Return the actual center labels and the certified set of padded tests. -/
def partition (d : V → V → ℚ) (points : List V) (T : Finset V) (m : ℕ) (D t rate : ℚ) :=
  let U := points.toFinset
  let r := radius d U T m D t rate
  let out := buildOrder points T (ball d U (r+t)) (ball d U (r-t))
  (fun x => firstCenter (fun y => decide (d y x ≤ r)) out.1, out.2)

variable [PseudoMetricSpace V] {d : V → V → ℚ}

omit [DecidableEq V] in
theorem ball_eq (agree : ∀ a b, (d a b : ℝ) = dist a b) (U : Finset V) (r : ℚ) :
    ball d U r = candidates U r := by
  funext v
  apply Finset.filter_congr
  intro x _
  rw [← agree]
  exact (Rat.cast_le (K := ℝ)).symm

omit [DecidableEq V] in
theorem passes_iff (agree : ∀ a b, (d a b : ℝ) = dist a b) (U T : Finset V) (D t rate r : ℚ) :
    passes d U T D t rate r = true ↔
      (D : ℝ)/4 ≤ r ∧ (r : ℝ) ≤ D/2 ∧
        ∑ x ∈ T, (1 - ballCount U x (r-t) / ballCount U x (r+t)) ≤ (T.card : ℝ) * rate := by
  rw [passes,decide_eq_true_eq]
  have eq : (score d U T r t : ℝ) =
      ∑ x ∈ T, (1 - ballCount U x (r-t) / ballCount U x (r+t)) := by
    unfold score
    simp only [ball_eq agree]
    push_cast
    rfl
  rw [← eq]
  norm_cast

omit [DecidableEq V] in
theorem radius_spec (agree : ∀ a b, (d a b : ℝ) = dist a b) (U T : Finset V) (sub : T ⊆ U)
    (m : ℕ) (hm : 0 < m) (D t rate : ℚ) (ht : 0 < t) (scale : D = 8*m*t)
    (size : Real.log U.card ≤ (m : ℝ) * rate) :
    passes d U T D t rate (radius d U T m D t rate) = true := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have scale' : (D : ℝ) = 8*m*t := by exact_mod_cast scale
  obtain ⟨i,hi,r,e,good⟩ := exists_grid_radius U T sub m hm D t ht' scale' rate size
  have eq : (mid D t i : ℝ) = r := by rw [e]; unfold mid; push_cast; rfl
  have hit := (passes_iff agree U T D t rate (mid D t i)).mpr (by rw [eq]; exact good)
  unfold radius
  cases h : ((List.range m).map (mid D t)).find? (passes d U T D t rate) with
  | none =>
    have miss := List.find?_eq_none.mp h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    simp [hit] at miss
  | some a => exact List.find?_some h

theorem partition_spec (agree : ∀ a b, (d a b : ℝ) = dist a b)
    (points : List V) (T : Finset V) (sub : T ⊆ points.toFinset) (m : ℕ) (hm : 0 < m)
    (D t rate : ℚ) (ht : 0 < t) (scale : D = 8*m*t)
    (size : Real.log points.toFinset.card ≤ (m : ℝ) * rate) :
    let out := partition d points T m D t rate
    out.2 ⊆ T ∧ ((T \ out.2).card : ℝ) ≤ T.card * (rate : ℝ) ∧
      (∀ a ∈ points, ∀ b ∈ points, out.1 a = out.1 b → dist a b ≤ D) ∧
      ∀ a ∈ out.2, ∀ b, dist a b ≤ t → out.1 a = out.1 b := by
  let r := radius d points.toFinset T m D t rate
  obtain ⟨low,high,avg⟩ := (passes_iff agree _ _ _ _ _ r).mp
    (radius_spec agree _ _ sub m hm D t rate ht scale size)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hd : 0 < (D : ℝ) := by rw [scale]; positivity
  have labels (x : V) :
      (fun y => decide (d y x ≤ r)) = (fun y => decide (dist y x ≤ (r : ℝ))) := by
    funext y
    simp [← agree]
  have h := (padding_at points T sub r D t rate (by linarith) high ht' avg).2
  simp only [partition,ball_eq agree,Rat.cast_add,Rat.cast_sub]
  change ((buildOrder points T _ _).2 ⊆ T) ∧ _
  simpa only [firstWithin,labels,r] using h

#print axioms radius_spec
#print axioms partition_spec
end CorrelationClustering.Astra.Grid
