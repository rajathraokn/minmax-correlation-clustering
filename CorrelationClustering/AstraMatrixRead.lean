import CorrelationClustering.AstraVertexBits
import CorrelationClustering.AstraQuery

namespace CorrelationClustering.Astra.Exec.Bits.Radial

variable {n : ℕ}

def pairRead (key : Fin n × Fin n) :
    List ((Fin n × Fin n) × (ℚ × ℕ)) → (ℚ × ℕ) × ℕ
  | [] => ((0,0),0)
  | (x,v)::tail =>
    let same := vertexTest x.1 key.1
    let cost := if same then 2*vertexFee n else vertexFee n
    if same && vertexTest x.2 key.2 then (v,cost) else
    let a := pairRead key tail
    (a.1,cost+a.2)

theorem pairRead_spec (key : Fin n × Fin n) (tab : List ((Fin n × Fin n) × (ℚ × ℕ))) :
    let a := pairRead key tab
    let z := lookupCount (0,0) key tab
    a.1 = z.1 ∧ a.2 ≤ z.2 * (2*vertexFee n) := by
  induction tab with
  | nil => simp [pairRead,lookupCount]
  | cons p tail ih =>
    obtain ⟨x,v⟩ := p
    have eq : (vertexTest x.1 key.1 && vertexTest x.2 key.2) = true ↔ x = key := by
      rw [Bool.and_eq_true,vertexTest_spec,vertexTest_spec,Prod.ext_iff]
    simp only [pairRead,lookupCount,eq]
    split
    · simp only [one_mul]
      exact ⟨trivial,by split <;> omega⟩
    · rw [Nat.add_mul,one_mul]
      exact ⟨ih.1,Nat.add_le_add (by split <;> omega) ih.2⟩

def meterMatrix (xs : List (Fin n)) (read : Query (Fin n)) :=
  let tab := (xs.product xs).map fun p => (p,read ([],p.1,p.2,p.1,p.2))
  ((fun i j =>
    let z := pairRead (i,j) tab
    (z.1.1,z.2)),(tab.map (fun x => x.2.2)).sum)

theorem meterMatrix_spec (xs : List (Fin n)) (read : Query (Fin n)) :
    let a := meterMatrix xs read
    ((fun i j => (a.1 i j).1),a.2) = readMatrix xs read ∧
    ∀ i j, (a.1 i j).2 ≤ xs.length^2 * (2*vertexFee n) := by
  let tab := (xs.product xs).map fun p => (p,read ([],p.1,p.2,p.1,p.2))
  constructor
  · refine Prod.ext ?_ rfl
    funext i j
    have e := congrArg Prod.fst ((pairRead_spec (i,j) tab).1.trans
      (lookupCount_spec (0,0) (i,j) tab).1)
    exact e
  · intro i j
    apply (pairRead_spec (i,j) tab).2.trans
    apply Nat.mul_le_mul_right
    have len : (xs.product xs).length = xs.length * xs.length := List.length_product xs xs
    simpa only [tab,List.length_map,len,sq] using
      (lookupCount_spec (0,0) (i,j) tab).2

def matrixBatch (xs : List (Fin n)) (read : Query (Fin n)) (keys : List (Fin n × Fin n)) :=
  let a := meterMatrix xs read
  let rows := keys.map (fun p => a.1 p.1 p.2)
  (rows.map Prod.fst,a.2,(rows.map Prod.snd).sum)

theorem matrixBatch_spec (xs : List (Fin n)) (read : Query (Fin n)) (keys : List (Fin n × Fin n)) :
    let a := matrixBatch xs read keys
    let z := readMatrix xs read
    a.1 = keys.map (fun p => z.1 p.1 p.2) ∧ a.2.1 = z.2 ∧
    a.2.2 ≤ keys.length * (xs.length^2 * (2*vertexFee n)) := by
  obtain ⟨eq,h⟩ := meterMatrix_spec xs read
  rw [← eq]
  simp only [matrixBatch,List.map_map,Function.comp_def]
  refine ⟨trivial,trivial,?_⟩
  induction keys with
  | nil => simp
  | cons p keys ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add (h p.1 p.2) ih

abbrev Ask (n : ℕ) (σ : Type*) := σ → Option ((Fin n × Fin n) × (ℚ → σ))

def idealReads {σ : Type*} (ask : Ask n σ) (d : Fin n → Fin n → ℚ) : ℕ → σ → σ
  | 0, s => s
  | k+1, s =>
    match ask s with
    | none => s
    | some (p,next) => idealReads ask d k (next (d p.1 p.2))

def paidReads {σ : Type*} (ask : Ask n σ) (d : Fin n → Fin n → ℚ × ℕ) : ℕ → σ → σ × ℕ
  | 0, s => (s,0)
  | k+1, s =>
    match ask s with
    | none => (s,0)
    | some (p,next) =>
      let a := d p.1 p.2
      let z := paidReads ask d k (next a.1)
      (z.1,a.2+z.2)

theorem paidReads_spec {σ : Type*} (ask : Ask n σ) (xs : List (Fin n)) (read : Query (Fin n))
    (k : ℕ) (s : σ) :
    let a := paidReads ask (meterMatrix xs read).1 k s
    a.1 = idealReads ask (readMatrix xs read).1 k s ∧
    a.2 ≤ k * (xs.length^2 * (2*vertexFee n)) := by
  obtain ⟨eq,h⟩ := meterMatrix_spec xs read
  rw [← eq]
  induction k generalizing s with
  | zero => simp [paidReads,idealReads]
  | succ k ih =>
    rw [paidReads,idealReads]
    cases ask s with
    | none => exact ⟨rfl,Nat.zero_le _⟩
    | some p =>
      obtain ⟨i,next⟩ := p
      obtain ⟨e,b⟩ := ih (next ((meterMatrix xs read).1 i.1 i.2).1)
      refine ⟨e,?_⟩
      rw [Nat.succ_mul,Nat.add_comm (_ * _)]
      exact Nat.add_le_add (h i.1 i.2) b

#print axioms pairRead_spec
#print axioms meterMatrix_spec
#print axioms matrixBatch_spec
#print axioms paidReads_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
