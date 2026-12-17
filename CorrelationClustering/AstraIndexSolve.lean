import CorrelationClustering.AstraIndexQuery
import CorrelationClustering.AstraIndexRecover

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] [Fintype κ] [Fintype ι]
  {ks : List κ} {ids : List ι} {rc : ι → ι → Bool × ℕ} {a : ℕ}
  {kc : κ → κ → Bool × ℕ} {b : ℕ}

def finishMask (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ)
    (rFee kFee : ℕ) (ls us : List ι) (xs js : List κ) (A : Matrix ι κ ℤ)
    (c : ι → ℤ) (M : ℕ) (s : List ι) :=
  let cache := cacheMask row ls s
  let g := fun i => (cache.1 i).1
  let out := indexRecover key xs js us M (keepTable g A) (keepRhs g c)
  let extra := cache.2 + gramLoads ls.length xs.length * loadFee ls.length xs.length rFee kFee
  (out.1,out.2+extra)

theorem finishMask_spec (ok : KeyCost rc a) (ri : ∀ i, i ∈ ids) (kj : ∀ j, j ∈ ks)
    (key : κ → κ → Bool × ℕ) (kFee : ℕ) (A : Matrix ι κ ℤ) (c : ι → ℤ) (M : ℕ)
    (s : List ι) (len : s.length ≤ ids.length) :
    let z := finishMask rc key a kFee ids ids.dedup ks ks.dedup A c M s
    let y := liveRecover key ks ids M (mask A s.toFinset) (rhs c s.toFinset)
    z.1 = y.1 ∧ z.2 ≤ y.2 + endingFee ids.length ks.length a kFee := by
  obtain ⟨eq,_,le⟩ := cacheMask_spec ok ri s len
  simp only [finishMask,eq,indexRecover_eq ri kj key M A c s.toFinset,endingFee]
  exact ⟨trivial,Nat.add_le_add_left (Nat.add_le_add_right le _) _⟩

def indexSolve (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ) (rFee kFee : ℕ)
    (ls : List ι) (xs : List κ) (A : Matrix ι κ ℤ) (c : ι → ℤ) (M : ℕ) :=
  let i := uniqueKeys row ls
  let j := uniqueKeys key xs
  let z := indexMeter row key rFee kFee xs j.1 ls (2*i.1.length) A c M
  let out := finishMask row key rFee kFee ls i.1 xs j.1 A c M z.1
  (out.1,i.2+j.2+z.2+out.2)

theorem indexSolve_spec (row : KeyCost rc a) (key : KeyCost kc b)
    (ri : ∀ i, i ∈ ids) (kj : ∀ j, j ∈ ks)
    (A : Matrix ι κ ℤ) (c : ι → ℤ) (M : ℕ) (pos : 1 ≤ M) (small : ∀ i j, |A i j| ≤ M) :
    let z := indexSolve rc kc a b ids ks A c M
    let u := liveMeter kc ks A c M ids
    let v := liveRecover kc ks ids M (mask A u.1) (rhs c u.1)
    z.1 = v.1 ∧ z.2 ≤ u.2 + v.2 + indexFee ids.length ks.length a b M (steps ι κ M) := by
  obtain ⟨ir,cr⟩ := uniqueKeys_spec row ids
  obtain ⟨ik,ck⟩ := uniqueKeys_spec key ks
  obtain ⟨eq,len,le⟩ := indexMeter_spec row ri kj kc b A c M pos small
  obtain ⟨val,fee⟩ := finishMask_spec row ri kj kc b A c M _ len
  rw [eq] at val fee
  simp only [indexSolve,ir,ik,indexFee]
  exact ⟨val,by omega⟩

#print axioms finishMask_spec
#print axioms indexSolve_spec
end CorrelationClustering.Astra.Exec.Bits
