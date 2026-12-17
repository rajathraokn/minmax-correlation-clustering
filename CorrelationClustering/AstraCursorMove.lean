import CorrelationClustering.AstraWireRead

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Move a bounded prefix onto the stack left of the head. -/
def cursorPush : ℕ → Tape → Tape → Tape
  | k+1, b::bs, left => cursorPush k bs (b::left)
  | _, _, left => left

theorem cursorPush_eq (p s left : Tape) :
    cursorPush p.length (p ++ s) left = p.reverse ++ left := by
  induction p generalizing left with
  | nil => simp [cursorPush]
  | cons b p ih => simp [cursorPush,ih]

#print axioms cursorPush_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def cursorBack : Tape → Tape → Tape × ℕ
  | [], s => (s,0)
  | b::bs, s =>
    let z := cursorBack bs (b::s)
    (z.1,z.2+1)

theorem cursorBack_eq (left s : Tape) :
    cursorBack left s = (left.reverse ++ s,left.length) := by
  induction left generalizing s with
  | nil => simp [cursorBack]
  | cons b left ih => simp [cursorBack,ih]

#print axioms cursorBack_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem cursorRow_eq {A : Type} (code : A → Option (Fin n)) (p : Fin n × A × ℕ)
    (s left : Tape) :
    cursorPush (2*labelWidth n) (wireRow code p ++ s) left = (wireRow code p).reverse ++ left := by
  have len : (wireRow code p).length = 2*labelWidth n := by
    simp only [wireRow,List.length_append,field_length,two_mul]
  rw [← len,cursorPush_eq]

#print axioms cursorRow_eq
end CorrelationClustering.Astra.Exec.Bits.Radial
