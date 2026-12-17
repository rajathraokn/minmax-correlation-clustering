import CorrelationClustering.AstraReader

namespace CorrelationClustering.Astra.Exec.Bits.Read
variable {n : ℕ}

def word : ℕ → Tape → Option (ℕ × Tape)
  | 0, s => some (0,s)
  | _+1, [] => none
  | w+1, b::s =>
    (word w s).map fun p => (2*p.1+(if b then 1 else 0),p.2)

theorem word_eq (w x : ℕ) (s : Tape) (fit : x < 2^w) :
    word w (field w x ++ s) = some (x,s) := by
  induction w generalizing x with
  | zero =>
    simp only [pow_zero] at fit
    simp [field,word,show x = 0 by omega]
  | succ w ih =>
    rw [pow_succ] at fit
    simp only [field,List.cons_append,word,ih (x/2) (by omega),Option.map_some,decide_eq_true_eq]
    congr 2
    split <;> omega

def vertex (n : ℕ) : Reader (Fin n) := fun _ s =>
  let z := word n.size s
  (z.bind (fun p => if h : p.1 < n then some (⟨p.1,h⟩,p.2) else none),4*n.size+2)

theorem reads_vertex (n : ℕ) : Reads vertexTape (fun _ => True) (vertex n) := by
  intro i _ k _ s
  have fit := i.isLt.trans (Nat.size_le.mp (le_refl n.size))
  have pos : 0 < n.size := by
    by_contra! h
    have hn := Nat.size_le.mp h
    rw [pow_zero] at hn
    omega
  simp only [vertex,vertexTape,word_eq _ _ _ fit,Option.bind,dif_pos i.isLt,field_length]
  exact ⟨trivial,by omega⟩

def integer (w : ℕ) : Reader ℤ
  | _, [] => (none,1)
  | _, b::s => ((word w s).map (fun p => (signed b p.1,p.2)),3*w+2)

theorem reads_integer (w : ℕ) : Reads (signedTape w) (fun x => x.natAbs ≤ w) (integer w) := by
  intro x hx k _ s
  simp only [signedTape,List.cons_append,integer,word_eq _ _ _ (hx.trans_lt Nat.lt_two_pow_self),
    Option.map_some,signed_abs,List.length_cons,field_length]
  exact ⟨trivial,by omega⟩

#print axioms word_eq
#print axioms reads_vertex
#print axioms reads_integer
end CorrelationClustering.Astra.Exec.Bits.Read
