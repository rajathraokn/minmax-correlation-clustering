import CorrelationClustering.AstraHistory

namespace CorrelationClustering.Astra.Exec.Bits.History
variable {w : ℕ}

abbrev Request (w : ℕ) := Addr w × Option Bool

def respond (m : Image w) (q : Request w) : Bool × Image w :=
  match q.2 with
  | none => (m q.1,m)
  | some b => (b,Function.update m q.1 b)

def access (h : Tape) (q : Request w) : (Bool × Tape) × ℕ :=
  match q.2 with
  | none =>
    let k := writeField w q.1.val []
    let z := seek k.1 h k.1 true
    ((z.1,h),k.2+z.2+1)
  | some b =>
    let k := writeField w q.1.val (b::h)
    ((b,k.1),k.2+2)

theorem access_spec {m : Image w} {h : Tape} (ok : Holds m h) (q : Request w) :
    let a := respond m q
    let z := access h q
    z.1.1 = a.1 ∧ Holds a.2 z.1.2 ∧ z.1.2.length ≤ h.length+(w+1) ∧ z.2 ≤ h.length+w+2 := by
  rcases q with ⟨i,_|b⟩
  · have t := ok i
    dsimp only at t
    simp only [respond,access,writeField_eq,List.append_nil]
    exact ⟨t.1,ok,by omega,by omega⟩
  · simp only [respond,access,writeField_eq,List.length_append,field_length,List.length_cons]
    exact ⟨trivial,put ok i b,by omega,by omega⟩

#print axioms access_spec
end CorrelationClustering.Astra.Exec.Bits.History
