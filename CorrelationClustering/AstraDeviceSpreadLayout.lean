import CorrelationClustering.AstraDeviceSpreadRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem spread_swap (k : ℕ) (x : Tape) :
    spreadCopies (k+1) x = x ++ spreadCopies k x := by
  induction k with
  | zero => simp [spreadCopies]
  | succ k ih => rw [spreadCopies,ih,List.append_assoc,← ih]; rfl

theorem spread_tag (k : ℕ) (x : Tape) :
    spreadCopies k (spreadWord true x) = tagged (spreadCopies k x).reverse := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spreadCopies,ih,spread_swap,List.reverse_append]
    simp [spreadWord,tagged,List.flatMap_append]

theorem spread_length (k : ℕ) (x : Tape) :
    (spreadCopies k x).length = k*x.length := by
  induction k with
  | zero => simp [spreadCopies]
  | succ k ih => rw [spreadCopies,List.length_append,ih,Nat.succ_mul]

def spreadRow (c : ℕ) (x : Tape) :=
  [false,false] ++ spreadCopies c x ++ [false,false]

theorem spread_layout (c : ℕ) (x a : Tape) :
    true::false::true::false::(spreadCopies c (spreadWord true x) ++
      true::false::true::false::false::a) = protect (spreadRow c x).reverse a := by
  rw [spread_tag,tagged_protect]
  simp [spreadRow,tagged,List.flatMap_append,List.append_assoc]

#print axioms spread_swap
#print axioms spread_tag
#print axioms spread_length
#print axioms spread_layout
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
