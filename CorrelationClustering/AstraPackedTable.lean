import CorrelationClustering.AstraPackedRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def packedMask (P : Finset (Fin n)) := (List.finRange n).map (maskBit P)

theorem packedMask_eq (P Q : Finset (Fin n)) :
    packedMask P = packedMask Q ↔ P = Q := by
  constructor
  · intro h
    ext i
    rw [← maskBit_iff,← maskBit_iff]
    have e : maskBit P i = maskBit Q i :=
      List.map_eq_map_iff.mp h i (List.mem_finRange i)
    rw [e]
  · rintro rfl; rfl

#print axioms packedMask_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def packedTable : RetainTable n → Tape
  | [] => [false]
  | (P,a)::tab => true :: (packedMask P ++ (packedWrite a.1 (packedTable tab)).1)

def packedSpan (n : ℕ) := 1+n+packedWidth n

theorem packedTable_length (tab : RetainTable n) :
    (packedTable tab).length = tab.length*packedSpan n+1 := by
  induction tab with
  | nil => simp [packedTable]
  | cons p tab ih =>
    obtain ⟨P,a⟩ := p
    simp only [packedTable,List.length_cons,List.length_append,packedMask,List.length_map,
      List.length_finRange,(packedWrite_spec _ _).1,ih,Nat.succ_mul,packedSpan]
    omega

#print axioms packedTable_length
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Allow two mask passes, a comparison and a full block skip on a miss. -/
def packedProbe (x : Fin n) (key : Tape) : ℕ → Tape → Fin n × ℕ
  | k+1,true::s =>
    let t := s.drop n
    if s.take n = key then
      let z := wireScan (some x) x (2*n) t
      (z.1.getD x,1+3*n+z.2)
    else
      let z := packedProbe x key k (t.drop (packedWidth n))
      (z.1,1+3*n+packedWidth n+z.2)
  | _,_ => (x,1)

def packedStep (n : ℕ) := 1+3*n+packedWidth n+2*n*wireStep n+1

theorem packedProbe_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (P : Finset (Fin n)) (x : Fin n) (tab : RetainTable n) (k : ℕ) (h : tab.length ≤ k) :
    let z := packedProbe x (packedMask P) k (packedTable tab)
    z.1 = (((maskScan xs P tab).1.map (fun a => sourceValue a.1.val x)).getD x) ∧
    z.2 ≤ tab.length*packedStep n+1 := by
  induction tab generalizing k with
  | nil => cases k <;> simp [packedTable,packedProbe,maskScan]
  | cons p tab ih =>
    obtain ⟨Q,a⟩ := p
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      specialize ih k h
      let t := (packedWrite a.1 (packedTable tab)).1
      have len : (packedMask Q).length = n := by simp [packedMask]
      have hd : (packedMask Q ++ t).drop n = t := by
        have eq : (packedMask Q ++ t).drop (packedMask Q).length = t := List.drop_left
        rwa [len] at eq
      have ht : (packedMask Q ++ t).take n = packedMask Q := by
        have eq : (packedMask Q ++ t).take (packedMask Q).length = packedMask Q := List.take_left
        rwa [len] at eq
      unfold t at hd ht
      obtain ⟨e,b⟩ := packedRead_spec a.1 (packedTable tab) x
      simp only [packedTable,packedProbe,hd,ht,packedMask_eq,maskScan,
        (maskMatch_spec all Q P).1,List.length_cons,Nat.succ_mul tab.length]
      split
      · simp only [e,Option.getD_some,Option.map_some]
        unfold packedStep
        exact ⟨trivial,by omega⟩
      · simp only [(packedWrite_spec _ _).2]
        unfold packedStep at *
        exact ⟨ih.1,by omega⟩

#print axioms packedProbe_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
