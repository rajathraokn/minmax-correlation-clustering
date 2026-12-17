import CorrelationClustering.AstraWordJobs

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Filter the whole stored set, charging one binary vertex comparison per element. -/
def maskBit (P : Finset (Fin n)) (i : Fin n) :=
  decide (P.filter (fun y => vertexTest y i)).Nonempty

theorem maskBit_iff (P : Finset (Fin n)) (i : Fin n) : maskBit P i = true ↔ i ∈ P := by
  simp [maskBit,Finset.Nonempty,vertexTest_spec]

#print axioms maskBit_iff
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskMatch (xs : List (Fin n)) (P Q : Finset (Fin n)) :=
  (xs.all (fun i => maskBit P i == maskBit Q i),
   xs.length * (1+(P.card+Q.card)*vertexFee n))

def maskCap (m : ℕ) := m*(1+(m+m)*(m+m+3))

theorem maskMatch_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (P Q : Finset (Fin n)) :
    ((maskMatch xs P Q).1 = true ↔ P = Q) ∧ (maskMatch xs P Q).2 ≤ maskCap xs.length := by
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have s : n.size ≤ xs.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  constructor
  · simp only [maskMatch,List.all_eq_true,beq_iff_eq]
    constructor
    · intro h
      ext i
      rw [← maskBit_iff,← maskBit_iff,h i (all i)]
    · rintro rfl i _
      rfl
  · have := Ratio.size_bound all P
    have := Ratio.size_bound all Q
    simp only [maskMatch,maskCap,vertexFee]
    gcongr

#print axioms maskMatch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskScan {α : Type*} (xs : List (Fin n)) (key : Finset (Fin n)) :
    List (Finset (Fin n) × α) → Option α × ℕ
  | [] => (none,0)
  | (P,z)::ps =>
    let t := maskMatch xs P key
    if t.1 then (some z,t.2) else
      let tail := maskScan xs key ps
      (tail.1,t.2+tail.2)

theorem maskScan_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    {α : Type*} (key : Finset (Fin n)) (tab : List (Finset (Fin n) × α)) :
    let a := maskScan xs key tab
    a.1 = tab.lookup key ∧ a.2 ≤ tab.length*maskCap xs.length := by
  induction tab with
  | nil => simp [maskScan]
  | cons p ps ih =>
    obtain ⟨P,z⟩ := p
    obtain ⟨e,b⟩ := maskMatch_spec all P key
    simp only [maskScan,e,List.lookup_cons,beq_iff_eq,List.length_cons,Nat.succ_mul]
    by_cases q : P = key
    · subst P
      exact ⟨by simp,by simp; omega⟩
    · have ne : (key == P) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp (Ne.symm q))
      simp only [q,ne,if_false]
      exact ⟨ih.1,by rw [Nat.add_comm]; exact Nat.add_le_add ih.2 b⟩

#print axioms maskScan_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskSeen (xs : List (Fin n)) (P : Finset (Fin n)) (ps : List (Finset (Fin n))) :=
  let t := maskScan xs P (ps.map (fun Q => (Q,())))
  (t.1.isSome,t.2)

theorem maskSeen_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (P : Finset (Fin n)) (ps : List (Finset (Fin n))) :
    ((maskSeen xs P ps).1 = true ↔ P ∈ ps) ∧ (maskSeen xs P ps).2 ≤ ps.length*maskCap xs.length := by
  have h := maskScan_spec all P (ps.map (fun Q => (Q,())))
  refine ⟨?_,by simpa only [List.length_map] using h.2⟩
  simp only [maskSeen,h.1]
  clear h
  induction ps with
  | nil => simp
  | cons Q ps ih =>
    by_cases e : P = Q
    · subst Q
      simp
    · have ne : (P == Q) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp e)
      simp [List.lookup_cons,e,ne,ih]

#print axioms maskSeen_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskDistinct (xs : List (Fin n)) : List (Finset (Fin n)) → List (Finset (Fin n)) × ℕ
  | [] => ([],0)
  | p::ps =>
    let d := maskDistinct xs ps
    let a := maskSeen xs p d.1
    (if a.1 then d.1 else p::d.1,d.2+a.2)

theorem maskDistinct_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (ps : List (Finset (Fin n))) :
    (maskDistinct xs ps).1 = (distinctCount ps).1 ∧
    (maskDistinct xs ps).2 ≤ (distinctCount ps).2 * maskCap xs.length := by
  induction ps with
  | nil => simp [maskDistinct,distinctCount]
  | cons p ps ih =>
    obtain ⟨e,b⟩ := maskSeen_spec all p (distinctCount ps).1
    simp only [maskDistinct,distinctCount,ih.1,e,add_mul]
    exact ⟨trivial,Nat.add_le_add ih.2 b⟩

#print axioms maskDistinct_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskChild (xs : List (Fin n)) (tab : List (Finset (Fin n) × Result (Fin n)))
    (P : Finset (Fin n)) (v : Fin n) :=
  let z := maskScan xs P tab
  match z.1 with
  | none => (v,z.2)
  | some a =>
    let t := tapeLabel (fun i => some (a.1 i)) v
    (t.1.getD v,z.2+t.2)

theorem maskChild_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (tab : List (Finset (Fin n) × Result (Fin n))) (P : Finset (Fin n)) (v : Fin n) :
    (maskChild xs tab P v).1 = (lookupCount (id,0) P tab).1.1 v ∧
    (maskChild xs tab P v).2 ≤ tab.length*maskCap xs.length + (n+2)^8 := by
  have eq : ((tab.lookup P).getD (id,0)) = (lookupCount (id,0) P tab).1 := by
    induction tab with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨Q,z⟩ := t
      by_cases h : Q = P
      · subst Q
        simp [lookupCount]
      · have ne : (P == Q) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp (Ne.symm h))
        simp [List.lookup_cons,h,ne,lookupCount,ih]
  obtain ⟨a,b⟩ := maskScan_spec all P tab
  simp only [maskChild,← eq,a]
  cases tab.lookup P with
  | none => exact ⟨rfl,b.trans (Nat.le_add_right _ _)⟩
  | some z =>
    obtain ⟨e,t⟩ := tapeLabel_spec (fun i => some (z.1 i)) v
    exact ⟨by simp only [e]; rfl,Nat.add_le_add b t⟩

#print axioms maskChild_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
