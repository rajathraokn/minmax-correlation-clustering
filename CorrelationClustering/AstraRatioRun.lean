import CorrelationClustering.AstraRatioRoot
import CorrelationClustering.AstraReadBound

namespace CorrelationClustering.Astra.Exec
variable {n : ℕ}

def ratioScale [DecidableEq (Fin n)] (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) : Result (Fin n) :=
  let xs := List.finRange n
  let z := readTrials db r h n le_rfl
  match z.1 with
  | none => (id,z.2)
  | some (B,w) =>
    if n = 0 then (id,z.2)
    else
      let out := if B = 0 then zeroTable xs w else ratioRoot xs B r w
      (out.1,z.2 + out.2*accessCap n r)

def ratioFee (n r : ℕ) := (scaleCap n r+scaleCap n r)*accessCap n r

theorem ratioScale_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    let a := ratioScale (reload G r).1 r (reload_aligned G r)
    let b := readScale (reload G r).1 r (reload_aligned G r)
    a.1 = b.1 ∧ a.2 ≤ b.2+ratioFee n r := by
  have eq := (readTrials_spec G r n le_rfl).1
  simp only [ratioScale,readScale,eq]
  cases h : (measuredTrials (List.finRange n) G.pos G.neg r n).1 with
  | none => exact ⟨rfl,Nat.le_add_right _ _⟩
  | some p =>
    obtain ⟨B,w⟩ := p
    dsimp only
    split
    · exact ⟨rfl,Nat.le_add_right _ _⟩
    next hn =>
      split
      · exact ⟨rfl,Nat.le_add_right _ _⟩
      · have hb := chosen_le G.pos G.neg r n B w h
        obtain ⟨same,cap⟩ := ratioRoot_spec (by simp : ∀ i : Fin n, i ∈ List.finRange n)
          (List.nodup_finRange n) B r w (by rw [List.length_finRange]; omega)
          (by rw [List.length_finRange]; exact hb)
        rw [List.length_finRange] at cap
        exact ⟨same,Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ cap)⟩

def ratioRun (G : SignedGraph (Fin n)) (r : ℕ) : Result (Fin n) :=
  let db := reload G r
  let z := @ratioScale n (Bits.binaryEq n) db.1 r (reload_aligned G r)
  (z.1,(z.2+db.2)*(Bits.vertexFee n+2*n.size))

def ratioExtra (n r : ℕ) := ratioFee n r * (Bits.vertexFee n+2*n.size)

theorem ratioRun_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    (ratioRun G r).1 = (readRun G r).1 ∧
    (ratioRun G r).2 ≤ (readRun G r).2 + ratioExtra n r := by
  obtain ⟨eq,le⟩ := ratioScale_spec G r
  simp only [ratioRun,readRun,ratioExtra]
  rw [Subsingleton.elim (Bits.binaryEq n) (inferInstance : DecidableEq (Fin n)),
    ← add_mul,add_right_comm _ _ (ratioFee n r)]
  exact ⟨eq,Nat.mul_le_mul_right _ (Nat.add_le_add_right le _)⟩

#print axioms ratioScale_spec
#print axioms ratioRun_spec
end CorrelationClustering.Astra.Exec
