import CorrelationClustering.AstraRootOffer

namespace CorrelationClustering.Astra.Exec.Mix
variable {n : ℕ} [DecidableEq (Fin n)]

def tryBudget (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) (B : ℕ) (hb : B ≤ n) : Response n r :=
  let t := slot db B
  let a := offer r B t.1.1 t.1.2 (h B hb)
  (a.1,a.2+t.2)

theorem tryBudget_eq (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) (B : ℕ) (hb : B ≤ n) :
    project (tryBudget db r h B hb) = readTrial db r h B hb := by
  simp only [tryBudget,readTrial,← offer_spec,project]

def searchDB (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) : (k : ℕ) → k ≤ n → Response n r
  | 0, hk =>
    let z := tryBudget db r h 0 hk
    (z.1,z.2+(4*n+8))
  | k+1, hk =>
    let a := searchDB db r h k (Nat.le_of_succ_le hk)
    match a.1 with
    | some _ => (a.1,a.2+(4*n+8))
    | none =>
      let z := tryBudget db r h (k+1) hk
      (z.1,a.2+z.2+(4*n+8))

theorem searchDB_eq (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) (k : ℕ) (hk : k ≤ n) :
    project (searchDB db r h k hk) = readTrials db r h k hk := by
  induction k with
  | zero => simp only [searchDB,readTrials,← tryBudget_eq,project]
  | succ k ih =>
    simp only [searchDB,readTrials,← ih,← tryBudget_eq,project]
    cases (searchDB db r h k (Nat.le_of_succ_le hk)).1 <;> rfl

#print axioms searchDB_eq
end CorrelationClustering.Astra.Exec.Mix
