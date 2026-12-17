import CorrelationClustering.AstraDeviceProbeTree

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def probeStart (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  probeTree xs B p.1 r xs.toFinset 1 p.2 read

def probeDispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => 0
  | some a =>
    if n = 0 then 0 else if a.B = 0 then 0 else probeStart a.B r a.read

theorem probe_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    probeDispatch db r h ≤ 1 * (indexedDispatch db r h).2 := by
  dsimp only [probeDispatch,indexedDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact Nat.zero_le _
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz,hn]
    simp only [hz,hn,if_false,indexedFinish,probeStart]
    apply le_trans (probe_tree List.mem_finRange a.B _ r _ _ _ a.read)
    apply Nat.mul_le_mul_left
    omega

#print axioms probe_dispatch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def probeBudget (G : SignedGraph (Fin n)) (r : ℕ) :=
  @probeDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

/-- Only a reservation for matrix comparisons. A whole-program
simulation must still establish the call sites and prepare each input. -/
theorem probe_budget (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    probeBudget G r ≤ (binaryWork G r)^2 := by
  have h : probeBudget G r ≤ 1 * (indexedRun G r).2 := by
    apply (@probe_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).trans
    apply Nat.mul_le_mul_left
    dsimp only [indexedRun]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))
  apply h.trans
  rw [indexedRun_eq,sq]
  apply Nat.mul_le_mul
  · have a := pass_seed hn hr
    unfold passBudget at a
    have : 0 < n*(2*(63*(n+2)^3)) := by positivity
    unfold binaryWork
    omega
  · unfold binaryWork
    omega

#print axioms probe_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for the grid through the branch decision including rational comparisons. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem matrix_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + probeBudget G r + 6177617 * codeBudget G r : ℕ) : ℝ) ≤
      6177627 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then probeBudget G j + 6177617 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 6177618 * (binaryWork G j)^2 := by
    unfold cost
    split
    · have h := probe_budget G hn ‹4 ≤ j›
      have g := code_budget G hn ‹4 ≤ j›
      omega
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 6177618 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = probeBudget G r + 6177617 * codeBudget G r := if_pos hr
  rw [Nat.add_assoc,← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+6177618 = 6177627 by norm_num] at steps
  exact steps hn

#print axioms matrix_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
