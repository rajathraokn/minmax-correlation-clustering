import CorrelationClustering.AstraGramRead

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*}

def maskedRead (flag : ι → Bool × ℕ) (u : Load ι) : Load ι := fun i =>
  let g := flag i
  if g.1 then
    let x := u i
    (x.1,g.2+x.2+1)
  else (0,g.2+1)

theorem maskedRead_spec (flag : ι → Bool × ℕ) (u : Load ι) (i : ι) :
    let z := maskedRead flag u i
    z.1 = (if (flag i).1 then (u i).1 else 0) ∧ z.2 ≤ (flag i).2+(u i).2+1 := by
  simp only [maskedRead]
  split <;> exact ⟨rfl,by omega⟩

variable [DecidableEq κ] [DecidableEq ι]
  {ids : List ι} {ks : List κ} {row : ι → ι → Bool × ℕ} {a : ℕ}

def finishReads (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ)
    (ls us : List ι) (xs js : List κ) (T : ι → κ → ℤ × ℕ)
    (c : ι → ℤ) (M : ℕ) (s : List ι) :=
  let cache := cacheMask row ls s
  let w := (gramCode us.length M).run
  let d := (recoverCode us.length js.length M).run
  let z := readGram xs us w.1 (fun j => maskedRead cache.1 (fun i => T i j))
    (maskedRead cache.1 (fun i => (c i,1)))
  let t := priced xs key d.1 z.1.1 z.1.2
  ((t.1.1.1.natAbs,fun j => (t.1.2 j).1.natAbs),
    t.2 + gramFee us.length xs.length M + (w.2+d.2) + (cache.2+z.2))

theorem finishReads_spec (ok : KeyCost row a) (ri : ∀ i, i ∈ ids) (kj : ∀ j, j ∈ ks)
    (key : κ → κ → Bool × ℕ) (b : ℕ) (T : ι → κ → ℤ × ℕ)
    (c : ι → ℤ) (M : ℕ) (s : List ι) (len : s.length ≤ ids.length)
    (bound : ∀ i j, (T i j).2 ≤ (ids.length*a+1)+(ks.length*b+1)) :
    let z := finishReads row key ids ids.dedup ks ks.dedup T c M s
    let y := finishMask row key a b ids ids.dedup ks ks.dedup (Matrix.of fun i j => (T i j).1) c M s
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  let f := (cacheMask row ids s).1
  let price := loadFee ids.length ks.length a b
  have mask (i : ι) : (f i).2 ≤ ids.length*a+1 := (cacheMask_spec ok ri s len).2.1 i
  have ht (j : κ) (i : ι) : (maskedRead f (fun u => T u j) i).2 ≤ price := by
    refine (maskedRead_spec _ _ _).2.trans ?_
    have := mask i
    have := bound i j
    unfold price loadFee
    omega
  have hc (i : ι) : (maskedRead f (fun u => (c u,1)) i).2 ≤ price := by
    refine (maskedRead_spec _ _ _).2.trans ?_
    have := mask i
    unfold price loadFee
    omega
  obtain ⟨eq,le⟩ := readGram_spec kj ids.dedup (gramCode ids.dedup.length M).run.1 _ _ ht hc
  have size : ids.dedup.length ≤ ids.length := List.Sublist.length_le (List.dedup_sublist _)
  have cost := le.trans (Nat.mul_le_mul_right price (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left 2 size)))
  simp only [(maskedRead_spec _ _ _).1] at eq
  unfold f at eq cost
  simp only [finishReads,finishMask,indexRecover,eq,keepTable,keepRhs,Matrix.of_apply]
  exact ⟨rfl,Nat.add_le_add_left (Nat.add_le_add_left cost _) _⟩

#print axioms maskedRead_spec
#print axioms finishReads_spec
end CorrelationClustering.Astra.Exec.Bits
