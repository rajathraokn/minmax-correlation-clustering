import CorrelationClustering.AstraPackedChild

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Search stored masks in order. Charge a full comparison on every visited mask. -/
def packedSeen (key : Tape) : List Tape → Bool × ℕ
  | [] => (false,0)
  | y::ys =>
    if y = key then (true,key.length+1) else
    let a := packedSeen key ys
    (a.1,key.length+1+a.2)

theorem packedSeen_spec (P : Finset (Fin n)) (ps : List (Finset (Fin n))) :
    let a := packedSeen (packedMask P) (ps.map packedMask)
    (a.1 = true ↔ P ∈ ps) ∧ a.2 ≤ ps.length*(n+1) := by
  have len : (packedMask P).length = n := by simp [packedMask]
  induction ps with
  | nil => simp [packedSeen]
  | cons Q ps ih =>
    simp only [List.map_cons,packedSeen,len,packedMask_eq,List.mem_cons,List.length_cons,
      Nat.succ_mul ps.length]
    split
    · next e => subst Q; simp
    · next e =>
      simp only [ih.1,Ne.symm e,false_or]
      exact ⟨trivial,by omega⟩

#print axioms packedSeen_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem packedLimit {m : ℕ} (hm : 0 < m) (h : n ≤ m) :
    packedMaskFee n + 2 + m*(n+1) ≤ m*maskCap m := by
  have s : n.size ≤ m := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h
  unfold packedMaskFee vertexFee maskCap
  calc
    _ ≤ m*(2+m*(m+m+3))+2+m*(m+1) := by gcongr
    _ ≤ _ := by
      cases m with
      | zero => omega
      | succ k => ring_nf; omega

#print axioms packedLimit
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Keep the last occurrence in each class. Retain the original key for the
child call and its bit vector for every subsequent comparison. -/
def packedKeys : List (Finset (Fin n)) → (List (Finset (Fin n)) × List Tape) × ℕ
  | [] => (([],[]),0)
  | P::ps =>
    let z := packedKeys ps
    let key := packedMask P
    let a := packedSeen key z.1.2
    (if a.1 then z.1 else (P::z.1.1,key::z.1.2),z.2+(packedMaskFee n+2+a.2))

theorem packedKeys_spec {m : ℕ} (hn : n ≤ m) (ps : List (Finset (Fin n))) (h : ps.length ≤ m) :
    let z := packedKeys ps
    z.1 = ((distinctCount ps).1,(distinctCount ps).1.map packedMask) ∧
    z.2 ≤ ps.length*(m*maskCap m) := by
  induction ps with
  | nil => simp [packedKeys,distinctCount]
  | cons P ps ih =>
    obtain ⟨eq,b⟩ := ih (by simp only [List.length_cons] at h; omega)
    obtain ⟨e,c⟩ := packedSeen_spec P (distinctCount ps).1
    have le : (distinctCount ps).1.length ≤ m := by
      rw [(distinct_spec ps).1]
      apply (List.dedup_sublist ps).length_le.trans
      simp only [List.length_cons] at h
      omega
    have cost := (Nat.add_le_add (le_refl (packedMaskFee n+2))
      (c.trans (Nat.mul_le_mul_right _ le))).trans (packedLimit (by simp only [List.length_cons] at h; omega) hn)
    simp only [packedKeys,distinctCount,eq,e,List.length_cons,Nat.succ_mul ps.length]
    refine ⟨?_,Nat.add_le_add b cost⟩
    split <;> rfl

#print axioms packedKeys_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def packedDistinct (ps : List (Finset (Fin n))) :=
  let z := packedKeys ps
  (z.1.1,z.2)

theorem packedDistinct_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (ps : List (Finset (Fin n))) (h : ps.length ≤ xs.length) :
    (packedDistinct ps).1 = (distinctCount ps).1 ∧
    (packedDistinct ps).2 ≤ xs.length^2*maskCap xs.length := by
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  obtain ⟨eq,b⟩ := packedKeys_spec hn ps h
  rw [sq,Nat.mul_assoc]
  exact ⟨by simp only [packedDistinct,eq],b.trans (Nat.mul_le_mul_right _ h)⟩

#print axioms packedDistinct_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
