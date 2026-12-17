import CorrelationClustering.AstraVerify

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V} {r : ℕ}

/-- Only count digit visits for verifying the sparse inequalities here.
Keep the same accepted table as in the integer scan. -/
def bitTrial (proc : Routine vs r) (pos neg : V → Finset V) (b : ℕ) : Attempt V :=
  let rs := (generate vs pos neg b r).1
  let t := (prepare (proc rs)).1
  let z := t.binary (laneBits vs.length r) rs
  (if z.1 then some (b,t.rat) else none,z.2)

theorem bitTrial_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (proc : Routine vs r)
    (pos neg : V → Finset V) (b : ℕ) (hb : b ≤ vs.length) :
    (bitTrial proc pos neg b).1 = (trial proc pos neg b).1 ∧
    (bitTrial proc pos neg b).2 ≤ arithmeticCap vs.length r := by
  let p := proc (rows vs pos neg b r)
  have ready := (prepare_spec all p).1
  obtain ⟨eq,cost⟩ := (prepare p).1.binary_spec ready _ (rows_small all nd pos neg b r hb)
  unfold p at eq
  simp only [bitTrial,trial,(generate_spec vs pos neg b r).1,eq,true_and]
  exact cost.trans (Nat.mul_le_mul_right _ (entries_bound all nd pos neg b r hb))

def bitTrials (proc : Routine vs r) (pos neg : V → Finset V) : ℕ → Attempt V
  | 0 => bitTrial proc pos neg 0
  | k+1 =>
    let prev := bitTrials proc pos neg k
    match prev.1 with
    | some _ => prev
    | none =>
      let z := bitTrial proc pos neg (k+1)
      (z.1,prev.2+z.2)

theorem bitTrials_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (proc : Routine vs r)
    (pos neg : V → Finset V) (k : ℕ) (hk : k ≤ vs.length) :
    (bitTrials proc pos neg k).1 = (trials proc pos neg k).1 ∧
    (bitTrials proc pos neg k).2 ≤ (k+1)*arithmeticCap vs.length r := by
  induction k with
  | zero =>
    rw [bitTrials,trials,zero_add,one_mul]
    exact bitTrial_spec all nd proc pos neg 0 hk
  | succ k ih =>
    obtain ⟨eq,le⟩ := ih (by omega)
    rw [bitTrials,trials]
    simp only [eq]
    cases (trials proc pos neg k).1 with
    | none =>
      obtain ⟨same,cost⟩ := bitTrial_spec all nd proc pos neg _ hk
      rw [Nat.succ_mul (k+1)]
      exact ⟨same,Nat.add_le_add le cost⟩
    | some z => exact ⟨eq,le.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- Run the binary scan and round its retained answer. The second component
charges only the bit arithmetic in the checks, excluding word preparation,
LP solving, access and rounding. -/
def bitRun (proc : Routine vs r) (pos neg : V → Finset V) : Result V :=
  let z := bitTrials proc pos neg vs.length
  match z.1 with
  | none => (id,z.2)
  | some (B,w) => (roundArray vs w B r,z.2)

theorem bitRun_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (proc : Routine vs r)
    (pos neg : V → Finset V) :
    (bitRun proc pos neg).1 = (checked proc pos neg).1 ∧
    (bitRun proc pos neg).2 ≤ (vs.length+524288)^(16*r+49) := by
  obtain ⟨eq,cost⟩ := bitTrials_spec all nd proc pos neg _ le_rfl
  have work := cost.trans (arithmetic_power _ _)
  rw [(checked_spec all nd proc pos neg).1]
  unfold bitRun run search
  simp only [eq,(trials_spec all nd proc pos neg _ le_rfl).1]
  cases scan (accepted (asSolver proc) vs pos neg r) vs.length <;> exact ⟨rfl,work⟩

/-- For the same output labels, two separate bounds on verification
arithmetic and on the cached implementation's measured operations. -/
theorem bitRun_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (small : ε ≤ 1) (proc : Routine (List.finRange n) ⌈4/ε⌉₊)
    (ok : Succeeds proc G.pos G.neg) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let cap := (max n 2)^⌈1400/ε⌉₊
    let out := bitRun proc G.pos G.neg
    (G.maxCost out.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    out.1 = (checked proc G.pos G.neg).1 ∧ out.2 ≤ cap^2 ∧
    (checked proc G.pos G.neg).2 ≤ cap := by
  let r := ⌈4/ε⌉₊
  obtain ⟨eq,le⟩ := bitRun_spec (by simp) (List.nodup_finRange n) proc G.pos G.neg
  rw [List.length_finRange] at le
  have depth : (r : ℝ)*ε ≤ 4+ε := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (4:ℝ)/ε))
    have less : (r : ℝ) - 1 < 4/ε := by unfold r; linarith
    linarith [(lt_div_iff₀ he).mp less]
  have half := uniform_power n he (k := 8*r+25) (by push_cast; linarith)
  refine ⟨?_,eq,le.trans ?_,(uniform_cost G ε he small proc).1⟩
  · rw [eq]
    exact (checked_fin G proc ok ε he (Nat.le_ceil _) q).1
  · apply le_trans _ (Nat.pow_le_pow_left half 2)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by unfold r; omega)

#print axioms bitRun_fin
#print axioms bitTrial_spec
#print axioms bitTrials_spec
#print axioms bitRun_spec
end CorrelationClustering.Astra.Exec
