import CorrelationClustering.AstraChosenWidth
import CorrelationClustering.AstraReadBound

namespace CorrelationClustering.Astra.Exec
open LP
variable {n : ℕ}

/-- An interchangeable rounding routine gets the vertex comparison
implementation and the table of the winning positive budget. -/
abbrev RoundProc (n : ℕ) :=
  DecidableEq (Fin n) → ℕ → (Col (Fin n) → ℚ) → Result (Fin n)

def RoundSpec (r : ℕ) (f : RoundProc n) (C : ℕ) :=
  ∀ B w, 0 < n → 0 < B → B ≤ n → PathSafe n r w →
    let a := f inferInstance B w
    a.1 = (scaleScan (List.finRange n) B r w).1 ∧ a.2*accessCap n r ≤ C

def useTable [dec : DecidableEq (Fin n)] (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) (f : RoundProc n) : Result (Fin n) :=
  let z := readTrials db r h n le_rfl
  match z.1 with
  | none => (id,z.2)
  | some (B,w) =>
    if n = 0 then (id,z.2)
    else
      let out := if B = 0 then zeroTable (List.finRange n) w else f dec B w
      (out.1,z.2 + out.2*accessCap n r)

theorem useTable_spec (G : SignedGraph (Fin n)) (r : ℕ)
    (f : RoundProc n) {C : ℕ} (ok : RoundSpec r f C) :
    let a := useTable (reload G r).1 r (reload_aligned G r) f
    let b := readScale (reload G r).1 r (reload_aligned G r)
    a.1 = b.1 ∧ a.2 ≤ b.2+C := by
  have eq := (readTrials_spec G r n le_rfl).1
  simp only [useTable,readScale,eq]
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
      next hb =>
        have safe := chosen_width (by simp : ∀ i : Fin n, i ∈ List.finRange n)
          (List.nodup_finRange n) G r B w (by rwa [List.length_finRange])
        rw [List.length_finRange] at safe
        obtain ⟨same,cap⟩ := ok B w (by omega) (by omega) (chosen_le _ _ _ _ _ _ h) safe
        exact ⟨same,Nat.add_le_add (Nat.le_add_right _ _) cap⟩

def drive (G : SignedGraph (Fin n)) (r : ℕ) (f : RoundProc n) : Result (Fin n) :=
  let db := reload G r
  let z := @useTable n (Bits.binaryEq n) db.1 r (reload_aligned G r) f
  (z.1,(z.2+db.2)*(Bits.vertexFee n+2*n.size))

theorem drive_spec (G : SignedGraph (Fin n)) (r : ℕ)
    (f : RoundProc n) {C : ℕ} (ok : RoundSpec r f C) :
    (drive G r f).1 = (readRun G r).1 ∧
    (drive G r f).2 ≤ (readRun G r).2 + C*(Bits.vertexFee n+2*n.size) := by
  obtain ⟨eq,le⟩ := useTable_spec G r f ok
  simp only [drive,readRun]
  rw [Subsingleton.elim (Bits.binaryEq n) (inferInstance : DecidableEq (Fin n)),
    ← add_mul,add_right_comm _ _ C]
  exact ⟨eq,Nat.mul_le_mul_right _ (Nat.add_le_add_right le _)⟩

#print axioms useTable_spec
#print axioms drive_spec
end CorrelationClustering.Astra.Exec
