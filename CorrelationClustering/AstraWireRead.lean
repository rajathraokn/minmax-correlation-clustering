import CorrelationClustering.AstraWireRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def wireParse (n : ℕ) (s : Tape) : Option (Fin n × Option (Fin n) × Tape) := do
  let (k,t) ← Read.word (labelWidth n) s
  let i ← labelDecode n k
  let (v,u) ← Read.word (labelWidth n) t
  return (i,labelDecode n v,u)

theorem wireParse_eq {A : Type} (code : A → Option (Fin n)) (p : Fin n × A × ℕ) (s : Tape) :
    wireParse n (wireRow code p ++ s) = some (p.1,code p.2.1,s) := by
  simp only [wireParse,wireRow,List.append_assoc,Read.word_eq _ _ _ (code_lt _),
    Option.bind_eq_bind,Option.bind,decode_code]
  rfl

#print axioms wireParse_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Count markers, field bits and vertex comparisons on valid tables. -/
def wireStep (n : ℕ) := 1 + 2 * labelWidth n + vertexFee n

def wireScan (fallback : Option (Fin n)) (x : Fin n) : ℕ → Tape → Option (Fin n) × ℕ
  | k+1, true::s =>
    match wireParse n s with
    | none => (fallback,wireStep n)
    | some (i,v,t) =>
      if vertexTest i x then (v,wireStep n) else
      let z := wireScan fallback x k t
      (z.1,wireStep n + z.2)
  | _, _ => (fallback,1)

theorem wireScan_spec {A : Type} (code : A → Option (Fin n)) (a : A) (x : Fin n)
    (rows : List (Fin n × A × ℕ)) (k : ℕ) (h : rows.length ≤ k) (s : Tape) :
    let z := wireScan (code a) x k (framed (wireRow code) rows ++ s)
    z.1 = code (fetch (a,0) x rows).1 ∧ z.2 ≤ rows.length * wireStep n + 1 := by
  induction rows generalizing k with
  | nil => cases k <;> simp [framed,wireScan,fetch]
  | cons p tail ih =>
    obtain ⟨i,v,b⟩ := p
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      specialize ih k h
      simp only [framed,List.cons_append,List.append_assoc,wireScan,wireParse_eq,
        vertexTest_spec,fetch,List.length_cons,Nat.succ_mul]
      split
      · exact ⟨rfl,by omega⟩
      · exact ⟨ih.1,by omega⟩

#print axioms wireScan_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
