import CorrelationClustering.AstraScoreTrace

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def meterScan {α : Type*} (p : α → (Bool × ℕ) × ℕ) :
    List α → ((Option α × ℕ) × ℕ) × ℕ
  | [] => (((none,0),0),0)
  | j::js =>
    let z := p j
    if z.1.1 then (((some j,1),z.1.2),z.2) else
    let a := meterScan p js
    (((a.1.1.1,a.1.1.2+1),z.1.2+a.1.2),z.2+a.2)

theorem meterScan_spec {α : Type*} (p : α → (Bool × ℕ) × ℕ) (f : α → Bool × ℕ)
    (C : ℕ) (js : List α) (h : ∀ j ∈ js, (p j).1 = f j ∧ (p j).2 ≤ C) :
    let a := meterScan p js
    a.1 = Ratio.scan f js ∧ a.2 ≤ a.1.1.2*C := by
  induction js with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons j js ih =>
    obtain ⟨eq,le⟩ := h j List.mem_cons_self
    obtain ⟨e,b⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [meterScan, Ratio.scan, eq]
    split
    · exact ⟨rfl, by simpa using le⟩
    · refine ⟨by rw [e], ?_⟩
      rw [Nat.succ_mul, Nat.add_comm (_ * C)]
      exact Nat.add_le_add le b

variable {V : Type*} [DecidableEq V]

def meterSearch (xs : List V) (d : V → V → ℚ) (U T : Finset V) (L p q r : ℕ) :=
  meterScan (meterScore xs d U T L p q) (ticks r)

theorem meterSearch_spec {xs : List V} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (d : V → V → ℚ) (U T : Finset V) (m k Z L p q r : ℕ)
    (hr : r ≤ m ∨ r ≤ 2*k) (hl : L ≤ 32768*Z ∨ L = lightZ k Z) :
    let a := meterSearch xs d U T L p q r
    a.1 = search xs d U T L p q r ∧
    a.2 ≤ a.1.1.2 * (T.card * (2*U.card)) * (room xs d m k Z)^4 := by
  dsimp only [meterSearch,search]
  rw [Nat.mul_assoc]
  apply meterScan_spec
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have := List.mem_range.mp hi
  apply meterScore_spec all nd d U T m k Z L p q _ _ hl
  rw [midpoint_spec]
  dsimp only
  omega

#print axioms meterScan_spec
#print axioms meterSearch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
