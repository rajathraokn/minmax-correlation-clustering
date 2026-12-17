import CorrelationClustering.AstraDevicePassCap

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def startBudget (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  treeBudget xs B p.1 r xs.toFinset 1 p.2 read

def dispatchBudget [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => 0
  | some a =>
    if n = 0 then 0 else if a.B = 0 then 0 else startBudget a.B r a.read

theorem dispatch_budget [DecidableEq (Fin n)] (db : List (Read.Block n))
    (r : ℕ) (h : aligned db r) :
    dispatchBudget db r h ≤ passBudget n * (indexedDispatch db r h).2 := by
  dsimp only [dispatchBudget,indexedDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact Nat.zero_le _
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz,hn]
    simp only [hz,hn,if_false,indexedFinish,startBudget]
    apply le_trans (tree_budget List.mem_finRange (List.nodup_finRange n) a.B _ r _ _ _ a.read)
    apply Nat.mul_le_mul_left
    omega

#print axioms dispatch_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def runBudget (G : SignedGraph (Fin n)) (r : ℕ) :=
  @dispatchBudget n (binaryEq n) (reload G r).1 r (reload_aligned G r)

/-- Only a reservation for counted_class calls. A whole-program
simulation must still establish the call sites and prepare each input. -/
theorem run_budget (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    runBudget G r ≤ (binaryWork G r)^2 := by
  have h : runBudget G r ≤ passBudget n * (indexedRun G r).2 := by
    apply (@dispatch_budget n (binaryEq n) (reload G r).1 r (reload_aligned G r)).trans
    apply Nat.mul_le_mul_left
    dsimp only [indexedRun]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))
  apply h.trans
  rw [indexedRun_eq,sq]
  apply Nat.mul_le_mul
  · apply (pass_seed hn hr).trans
    unfold binaryWork
    omega
  · unfold binaryWork
    omega

#print axioms run_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
