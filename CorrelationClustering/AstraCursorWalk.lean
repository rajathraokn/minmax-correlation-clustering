import CorrelationClustering.AstraCursorMove

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Record the exact prefix traversed before a hit or the end marker. -/
def cursorWalk (fallback : Option (Fin n)) (x : Fin n) :
    ℕ → Tape → Tape → (Option (Fin n) × ℕ) × Tape × Tape
  | k+1, true::s, left =>
    match wireParse n s with
    | none => ((fallback,wireStep n),left,true::s)
    | some (i,v,t) =>
      let l := cursorPush (2*labelWidth n) s (true::left)
      if vertexTest i x then ((v,wireStep n),l,t) else
      let z := cursorWalk fallback x k t l
      ((z.1.1,wireStep n+z.1.2),z.2)
  | _, false::s, left => ((fallback,1),false::left,s)
  | _, s, left => ((fallback,1),left,s)

theorem cursorWalk_spec {A : Type} (code : A → Option (Fin n)) (a : A) (x : Fin n)
    (rows : List (Fin n × A × ℕ)) (k : ℕ) (h : rows.length ≤ k) (s left : Tape) :
    let t := framed (wireRow code) rows ++ s
    let z := cursorWalk (code a) x k t left
    z.1 = wireScan (code a) x k t ∧ z.2.1.reverse ++ z.2.2 = left.reverse ++ t := by
  induction rows generalizing k left with
  | nil => cases k <;> simp [framed,cursorWalk,wireScan]
  | cons p tail ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      specialize ih k h ((wireRow code p).reverse ++ true::left)
      simp only [framed,List.cons_append,List.append_assoc,cursorWalk,wireScan,
        wireParse_eq,cursorRow_eq]
      split
      · simp
      · simp [ih.1,ih.2]

#print axioms cursorWalk_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Return to the starting cell and charge both directions of travel.
The counter on the return walk gives the exact number of bits pushed. -/
def cursorTurn (fallback : Option (Fin n)) (x : Fin n) (k : ℕ) (s : Tape) :=
  let z := cursorWalk fallback x k s []
  let back := cursorBack z.2.1 z.2.2
  (z.1.1,z.1.2+2*back.2,back.1)

theorem cursorTurn_spec {A : Type} (code : A → Option (Fin n)) (a : A) (x : Fin n)
    (rows : List (Fin n × A × ℕ)) (k : ℕ) (h : rows.length ≤ k) :
    let t := framed (wireRow code) rows ++ []
    let z := cursorTurn (code a) x k t
    z.1 = code (fetch (a,0) x rows).1 ∧ z.2.2 = t ∧
    z.2.1 ≤ rows.length * wireStep n + 1 + 2 * wireSize n rows.length := by
  obtain ⟨eq,restore⟩ := cursorWalk_spec code a x rows k h [] []
  obtain ⟨hit,b⟩ := wireScan_spec code a x rows k h []
  have len := congrArg List.length restore
  simp only [List.length_append,List.length_reverse,List.length_nil,wire_length] at len
  simp only [cursorTurn,cursorBack_eq,eq]
  exact ⟨hit,restore,by omega⟩

#print axioms cursorTurn_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
