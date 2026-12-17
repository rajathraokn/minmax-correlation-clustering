import CorrelationClustering.AstraAssembleZero

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def zDispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : Retained n × ℕ :=
  let stop : Retained n := (⟨⟨[],id⟩,Nat.zero_le _⟩,0)
  match (searchDB db r h n le_rfl).1 with
  | none => (stop,0)
  | some a =>
    if n = 0 then (stop,0)
    else if a.B = 0 then
      let z := zBuilt (List.finRange n) a.read
      have fit : z.1.rows.length ≤ n := by simp [z,zBuilt]
      ((⟨z.1,fit⟩,0),z.2)
    else (retainFinish a.B r a.read,0)

theorem zDispatch_spec [inst : DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :
    (zDispatch db r h).1 = retainDispatch db r h ∧ (zDispatch db r h).2 ≤ zCap n n + matrixFrames n + (indexedDispatch db r h).2 := by
  have de : inst = sourceEq n := Subsingleton.elim _ _
  subst inst
  unfold zDispatch retainDispatch indexedDispatch
  dsimp only
  cases (searchDB db r h n le_rfl).1 with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some a =>
    by_cases hn : n = 0
    · simp only [hn,if_true]; exact ⟨trivial,Nat.zero_le _⟩
    simp only [hn,if_false]
    by_cases hz : a.B = 0
    · obtain ⟨eq,b⟩ := zBuilt_spec (List.finRange n) a.read
      rw [List.length_finRange] at b
      simp only [hz,if_true]
      exact ⟨Prod.ext (Subtype.ext eq) rfl,b.trans (Nat.add_le_add le_rfl (Nat.le_add_left _ _))⟩
    · simp only [hz,if_false]; exact ⟨trivial,Nat.zero_le _⟩

#print axioms zDispatch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def zOutput (G : SignedGraph (Fin n)) (r : ℕ) :=
  let d := @zDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)
  let a := wireEmit d.1.1
  (a.1,d.1.2+a.2+d.2)

def zTotal (G : SignedGraph (Fin n)) (r : ℕ) :=
  walkedAudit G r + runPayload G r + (zOutput G r).2

theorem zOutput_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    (zOutput G r).1 = (wireOutput G r).1 ∧
    zTotal G r ≤ wireTotal G r + (binaryWork G r)^2 := by
  obtain ⟨eq,b⟩ := @zDispatch_spec n (binaryEq n) (reload G r).1 r (reload_aligned G r)
  have db : (@indexedDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)).2 ≤
      (binaryRun G r).2 := by
    rw [← indexedRun_eq]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))
  have pay := b.trans (Nat.add_le_add (assembleBudget n r) db)
  have room : (seedFee n r)^2 + seedFee n r + (binaryRun G r).2 ≤ (binaryWork G r)^2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (binaryRun G r).2
    have sqSeed := Nat.le_self_pow (by decide : 2 ≠ 0) (seedFee n r)
    unfold binaryWork
    ring_nf
    omega
  simp only [zTotal,zOutput,wireTotal,wireOutput,retainDriver,eq]
  exact ⟨trivial,by omega⟩

#print axioms zOutput_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Sufficient residual-cost contract for this output vector. A full bit bound
also needs the implementation coverage argument and a proof of the premise. -/
theorem zBranch_shape (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) (extra : ℕ → ℕ) (A e : ℕ) (two : 2 ≤ e)
    (cap : ∀ r, 2 ≤ n → extra r ≤ A * (binaryWork G r)^e) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + extra r : ℕ) : ℝ) ≤
      (9 + A) * ((n : ℝ)^(1600720/δ))^e) := by
  intro δ r a
  have ext (j : ℕ) (hn : 2 ≤ n) :
      (binaryWork G j)^2 + extra j ≤ (1+A)*(binaryWork G j)^e := by
    have pos : 0 < binaryWork G j := by unfold binaryWork seedFee; positivity
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_right pos two) (cap j hn)
  obtain ⟨len,eq,approx,base⟩ := wire_shape G ε he q
    (fun j => (binaryWork G j)^2 + extra j) (1+A) e two ext
  obtain ⟨out,b⟩ := zOutput_spec G r
  dsimp only [a]
  rw [out]
  refine ⟨len,eq,approx,fun hn => ?_⟩
  have h := base hn
  rw [Nat.cast_add (R := ℝ) 1 A,Nat.cast_one,← add_assoc (8 : ℝ)] at h
  norm_num only [show (8 : ℝ) + 1 = 9 by norm_num] at h
  apply le_trans _ h
  exact_mod_cast (show zTotal G r + extra r ≤
    wireTotal G r + ((binaryWork G r)^2 + extra r) by omega)

#print axioms zBranch_shape
end CorrelationClustering.Astra.Exec.Bits.Radial
