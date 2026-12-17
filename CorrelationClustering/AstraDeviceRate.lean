import CorrelationClustering.AstraDeviceIO
import CorrelationClustering.AstraZBranchDriver

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

structure Program where
  states : ℕ
  start : Fin states
  code : Table (Fin states)

/-- Only stack one holds the result. The terminal state and scratch
stacks can contain arbitrary data, but the machine must have halted. -/
def Outputs (p : Program) {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ)
    (f : Fin n → Fin n) (k : ℕ) :=
  ∃ d, Stops p.code (p.start,graphInput G r) d k ∧ d.2.1 = labelBits f

theorem output_unique {p : Program} {n : ℕ} {G : SignedGraph (Fin n)} {r i j : ℕ}
    {f g : Fin n → Fin n} (a : Outputs p G r f i) (b : Outputs p G r g j) :
    i = j ∧ f = g := by
  obtain ⟨d,h,x⟩ := a
  obtain ⟨e,u,y⟩ := b
  obtain ⟨eq,rfl⟩ := stops_unique h u
  exact ⟨eq,labelBits_injective (x.symm.trans y)⟩

#print axioms output_unique
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History

/-- A single finite transition table must handle all n, all graphs, and
all integer depths used by the approximation, including zero optimum. -/
def Implements (p : Program) (A e : ℕ) : Prop :=
  ∀ {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ), 4 ≤ r →
    ∃ k, Outputs p G r (indexedRun G r).1 k ∧
      (2 ≤ n → k ≤ zTotal G r + A * (binaryWork G r)^e)

/-- The target uses one actual halting execution for all comparators. -/
def Rate (p : Program) (A e : ℕ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ {n : ℕ} (G : SignedGraph (Fin n)),
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    ∃ (f : Fin n → Fin n) (k : ℕ), Outputs p G r f k ∧
      (∀ q : Fin n → Fin n, (G.maxCost f : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q) ∧
      (2 ≤ n → (k : ℝ) ≤ (9 + A) * ((n : ℝ)^(1600720/δ))^e)

/-- Conditional transfer only. Constructing the uniform implementation
and bounding all its steps is still required. -/
theorem machine_rate {p : Program} {A e : ℕ} (he : 2 ≤ e) (h : Implements p A e) :
    Rate p A e := by
  intro ε pos n G δ r
  have hd : 0 < δ := lt_min pos zero_lt_one
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have a : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ hd).mpr (by linarith)
    exact_mod_cast a.trans (Nat.le_ceil (4/δ))
  obtain ⟨k,run,bound⟩ := h G r hr
  have z (q : Fin n → Fin n) := zBranch_shape G ε pos q
    (fun j => A * (binaryWork G j)^e) A e he (fun _ _ => le_rfl)
  refine ⟨(indexedRun G r).1,k,run,fun q => ?_,fun hn => ?_⟩
  · obtain ⟨_,eq,b,_⟩ := z q
    rw [eq] at b
    exact b
  · exact (Nat.cast_le.mpr (bound hn)).trans ((z id).2.2.2 hn)

#print axioms machine_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
