import CorrelationClustering.AstraInteger

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V} {r : ℕ}

def asSolver (proc : Routine vs r) : Solver V :=
  limited vs.length r (fun rs => unpack (proc rs))

abbrev Attempt (V : Type*) := Option (ℕ × (Col V → ℚ)) × ℕ

/-- Retain the successful table as a closure over the assembled cells.
The LP routine is called once. Its internal work is excluded. -/
def trial (proc : Routine vs r) (pos neg : V → Finset V) (b : ℕ) : Attempt V :=
  let rs := generate vs pos neg b r
  let t := prepare (proc rs.1)
  let z := t.1.verify rs.1
  (if z.1 then some (b,t.1.rat) else none,rs.2 + t.2 + z.2)

def trialCap (n r : ℕ) := genCap n r + buildCap n r + checkCap n r*(accessCap n r+2)

theorem trial_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (proc : Routine vs r) (pos neg : V → Finset V) (b : ℕ) (hb : b ≤ vs.length) :
    let solver := asSolver proc
    (trial proc pos neg b).1 =
      (if accepted solver vs pos neg r b then some (b,solver (rows vs pos neg b r)) else none) ∧
    (trial proc pos neg b).2 ≤ trialCap vs.length r := by
  obtain ⟨eq,le⟩ := generate_spec vs pos neg b r
  let rs := rows vs pos neg b r
  let p := proc rs
  obtain ⟨ready,cost⟩ := prepare_spec all p
  obtain ⟨same,work⟩ := (prepare p).1.verify_spec ready rs
  simp only [trial,eq]
  constructor
  · rw [same,prepare_eq all]
    rfl
  · exact Nat.add_le_add (Nat.add_le_add le cost) (work.trans
      (Nat.mul_le_mul_right _ (entries_bound all nd pos neg b r hb)))

def trials (proc : Routine vs r) (pos neg : V → Finset V) : ℕ → Attempt V
  | 0 => trial proc pos neg 0
  | k+1 =>
    let prev := trials proc pos neg k
    match prev.1 with
    | some _ => prev
    | none =>
      let z := trial proc pos neg (k+1)
      (z.1,prev.2+z.2)

theorem trials_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (proc : Routine vs r) (pos neg : V → Finset V) (k : ℕ) (hk : k ≤ vs.length) :
    let solver := asSolver proc
    let out := trials proc pos neg k
    out.1 = (scan (accepted solver vs pos neg r) k).map
      (fun b => (b,solver (rows vs pos neg b r))) ∧
    out.2 ≤ (k+1)*trialCap vs.length r := by
  dsimp only
  induction k with
  | zero =>
    obtain ⟨eq,le⟩ := trial_spec all nd proc pos neg 0 hk
    simp only [trials,eq,scan,zero_add,one_mul]
    split <;> exact ⟨rfl,le⟩
  | succ k ih =>
    obtain ⟨eq,le⟩ := ih (by omega)
    rw [trials,scan]
    simp only [eq]
    cases prev : scan (accepted (asSolver proc) vs pos neg r) k with
    | some b =>
      exact ⟨eq.trans (by rw [prev]),le.trans (Nat.mul_le_mul_right _ (by omega))⟩
    | none =>
      obtain ⟨same,cost⟩ := trial_spec all nd proc pos neg (k+1) hk
      have total := Nat.add_le_add le cost
      rw [← Nat.succ_mul] at total
      simp only [Option.map_none,same]
      split <;> exact ⟨rfl,total⟩

#print axioms trial_spec
#print axioms trials_spec
end CorrelationClustering.Astra.Exec
