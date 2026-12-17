import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Earliest-center partitions for the light-vertex padding step. -/
namespace CorrelationClustering.Astra
variable {V : Type*} [PseudoMetricSpace V]

/-- The order breaks ties. Closed balls include points at the chosen radius. -/
def firstCenter (hit : V → Bool) : List V → Option V
  | [] => none
  | c :: cs => if hit c then some c else firstCenter hit cs

noncomputable abbrev firstWithin (r : ℝ) (v : V) :=
  firstCenter (fun c => decide (dist c v ≤ r))

theorem center_close {cs : List V} {c v : V} {r : ℝ}
    (h : firstWithin r v cs = some c) : dist c v ≤ r := by
  induction cs with
  | nil => simp [firstWithin, firstCenter] at h
  | cons a cs ih =>
    by_cases ha : dist a v ≤ r
    · simp [firstWithin, firstCenter, ha] at h
      simpa [← h] using ha
    · exact ih (by simpa [firstWithin, firstCenter, ha] using h)

/-- Every nonempty part labeled by a center has diameter at most twice the radius. -/
theorem center_part_diameter {cs : List V} {c v w : V} {r : ℝ}
    (hv : firstWithin r v cs = some c) (hw : firstWithin r w cs = some c) :
    dist v w ≤ 2 * r := by
  linarith [dist_triangle v c w, dist_comm v c, center_close hv, center_close hw]

/-- If the earliest outer-ball center is in the inner ball, the whole test ball
receives its label. This holds for every order, including ties. -/
theorem inner_winner_pads {cs : List V} {c v : V} {r t : ℝ}
    (winner : firstWithin (r + t) v cs = some c) (inner : dist c v ≤ r - t)
    (w : V) (near : dist v w ≤ t) : firstWithin r w cs = some c := by
  induction cs with
  | nil => simp [firstWithin, firstCenter] at winner
  | cons a cs ih =>
    by_cases outer : dist a v ≤ r + t
    · simp [firstWithin, firstCenter, outer] at winner
      subst a
      have hit : dist c w ≤ r := by linarith [dist_triangle c v w]
      simp [firstWithin, firstCenter, hit]
    · have miss : ¬ dist a w ≤ r := by
        linarith [dist_triangle a w v, dist_comm w v]
      simpa [firstWithin, firstCenter, miss] using ih (by simpa [firstWithin, firstCenter, outer] using winner)

/-- Summing outer-ring failure probabilities over adjacent radius intervals
costs only the logarithmic growth of the ball volume. -/
theorem ring_failure_sum (a : ℕ → ℝ) (pos : ∀ i, 0 < a i) (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 - a i / a (i + 1)) ≤ Real.log (a m) - Real.log (a 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h := Real.log_le_sub_one_of_pos (div_pos (pos m) (pos (m + 1)))
    rw [Real.log_div (pos m).ne' (pos (m + 1)).ne'] at h
    linarith

/-- A single radius index works for all designated tests in aggregate. -/
theorem exists_good_ring {T : Type*} (tests : Finset T) (a : T → ℕ → ℝ)
    (m : ℕ) (hm : 0 < m) (pos : ∀ v ∈ tests, ∀ i, 0 < a v i)
    (rate : ℝ) (growth : ∀ v ∈ tests, Real.log (a v m) - Real.log (a v 0) ≤ (m : ℝ) * rate) :
    ∃ i ∈ Finset.range m, ∑ v ∈ tests, (1 - a v i / a v (i + 1)) ≤
      (tests.card : ℝ) * rate := by
  apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm))
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _v ∈ tests, (m : ℝ) * rate := Finset.sum_le_sum fun v hv =>
      (ring_failure_sum (a v) (pos v hv) m).trans (growth v hv)
    _ = _ := by simp; ring

/-- Number of available centers in a closed test ball. -/
noncomputable def ballCount (centers : Finset V) (v : V) (r : ℝ) : ℝ :=
  ((centers.filter (fun c => dist c v ≤ r)).card : ℝ)

/-- The midpoint grid produces an admissible radius shared by every test.
With m = 2ℓ, the test radius is D/(16ℓ). -/
theorem exists_grid_radius (centers tests : Finset V) (sub : tests ⊆ centers)
    (m : ℕ) (hm : 0 < m) (D t : ℝ) (ht : 0 < t) (scale : D = 8 * m * t)
    (rate : ℝ) (size : Real.log centers.card ≤ (m : ℝ) * rate) :
    ∃ i : ℕ, i < m ∧ ∃ r : ℝ, r = D/4 + 2*i*t + t ∧ D / 4 ≤ r ∧ r ≤ D / 2 ∧
      ∑ v ∈ tests, (1 - ballCount centers v (r-t) / ballCount centers v (r+t)) ≤
        (tests.card : ℝ) * rate := by
  let a (v : V) (i : ℕ) := ballCount centers v (D/4 + 2*i*t)
  have hD : 0 ≤ D := by rw [scale]; positivity
  have one (v) (hv : v ∈ tests) (i : ℕ) : 1 ≤ a v i := by
    change (1 : ℝ) ≤ ((centers.filter _).card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr
      ⟨sub hv, by rw [dist_self]; positivity⟩⟩
  have upper (v) : a v m ≤ centers.card := by
    unfold a ballCount
    exact_mod_cast Finset.card_filter_le centers _
  obtain ⟨i, hi, good⟩ := exists_good_ring tests a m hm
    (fun v hv j => lt_of_lt_of_le zero_lt_one (one v hv j)) rate (fun v hv => by
      have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one (one v hv m)) (upper v)
      linarith [Real.log_nonneg (one v hv 0)])
  have hidx : (i : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.mp hi
  have nonneg : 0 ≤ 2*(i : ℝ)*t := by positivity
  refine ⟨i,Finset.mem_range.mp hi,D/4 + 2*i*t + t,rfl, by linarith, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hidx ht.le]
  · have right : D/4 + 2*i*t + t + t = D/4 + 2*(↑(i+1 : ℕ) : ℝ)*t := by
      push_cast; ring
    simpa only [add_sub_cancel_right, right] using good

theorem exists_padding_radius (centers tests : Finset V) (sub : tests ⊆ centers)
    (m : ℕ) (hm : 0 < m) (D t : ℝ) (ht : 0 < t) (scale : D = 8 * m * t)
    (rate : ℝ) (size : Real.log centers.card ≤ (m : ℝ) * rate) :
    ∃ r : ℝ, D / 4 ≤ r ∧ r ≤ D / 2 ∧
      ∑ v ∈ tests, (1 - ballCount centers v (r-t) / ballCount centers v (r+t)) ≤
        (tests.card : ℝ) * rate := by
  obtain ⟨_,_,r,_,ok⟩ := exists_grid_radius centers tests sub m hm D t ht scale rate size
  exact ⟨r,ok⟩

#print axioms exists_padding_radius
#print axioms exists_good_ring
#print axioms ring_failure_sum
#print axioms center_part_diameter
#print axioms inner_winner_pads
end CorrelationClustering.Astra
