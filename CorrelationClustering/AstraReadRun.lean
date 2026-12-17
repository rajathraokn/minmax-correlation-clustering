import CorrelationClustering.AstraReadTrials

namespace CorrelationClustering.Astra.Exec
variable {n : ℕ}

def readScale [DecidableEq (Fin n)] (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) : Result (Fin n) :=
  let xs := List.finRange n
  let z := readTrials db r h n le_rfl
  match z.1 with
  | none => (id,z.2)
  | some (B,w) =>
    if n = 0 then (id,z.2)
    else
      let out := if B = 0 then zeroTable xs w else scaleScan xs B r w
      (out.1,z.2 + out.2*accessCap n r)

theorem readScale_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    let a := readScale (reload G r).1 r (reload_aligned G r)
    let b := scaleRun (List.finRange n) G.pos G.neg r
    a.1 = b.1 ∧ a.2 ≤ b.2+(n+1)*trialFee n := by
  obtain ⟨eq,le⟩ := readTrials_spec G r n le_rfl
  simp only [scaleRun,readScale,eq,List.length_finRange]
  cases (measuredTrials (List.finRange n) G.pos G.neg r n).1 with
  | none => exact ⟨rfl,le⟩
  | some p =>
    obtain ⟨B,w⟩ := p
    dsimp only
    split
    · exact ⟨rfl,le⟩
    · exact ⟨rfl,by omega⟩

/-- Generate and encode every budget once. Only the decoded table and
its erased alignment proof are supplied to the trial and rounding code. -/
def readRun (G : SignedGraph (Fin n)) (r : ℕ) : Result (Fin n) :=
  let db := reload G r
  let z := @readScale n (Bits.binaryEq n) db.1 r (reload_aligned G r)
  (z.1,(z.2+db.2)*(Bits.vertexFee n+2*n.size))

def readExtra (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((n+1)*trialFee n+(reload G r).2)*(Bits.vertexFee n+2*n.size)

theorem readRun_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    (readRun G r).1 = (vertexRun G r).1 ∧
    (readRun G r).2 ≤ (vertexRun G r).2 + readExtra G r := by
  obtain ⟨eq,le⟩ := readScale_spec G r
  simp only [readRun,vertexRun,readExtra]
  rw [Subsingleton.elim (Bits.binaryEq n) (inferInstance : DecidableEq (Fin n))]
  rw [← add_mul,← add_assoc]
  exact ⟨eq,Nat.mul_le_mul_right _ (Nat.add_le_add_right le _)⟩

#print axioms readScale_spec
#print axioms readRun_spec
end CorrelationClustering.Astra.Exec
