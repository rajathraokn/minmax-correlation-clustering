import CorrelationClustering.AstraDeviceStencil

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def repeatedMask (tag : Bool) (x : Tape) : ℕ → Tape → Tape
  | 0, a => a
  | n+1, a => repeatedMask tag x n (if tag then true::protect x a else protect x a)

theorem stencil_many (n : ℕ) (x a t z u : Tape) :
    drive stencil (n*(6*x.length+3)) (.again,a,protect x.reverse t,z,unary n ++ (false::u)) =
      some (.again,repeatedMask true x n a,protect x.reverse t,z,false::u) := by
  induction n generalizing a with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm,show 6*x.length+3 = 1+(6*x.length+2) by omega]
    have start : drive stencil 1
        (.again,a,protect x.reverse t,z,unary (n+1) ++ (false::u)) =
        some (.read true,protect [] a,protect x.reverse t,protect [] z,unary n ++ (false::u)) := rfl
    rw [Nat.add_assoc,drive_join _ start,drive_join _ (stencil_one true x a t z _)]
    rw [show 1+(6*x.length+2) = 6*x.length+3 by omega]
    exact ih _

#print axioms stencil_many
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def stencilCost (n m : ℕ) := 9*m+5+n*(6*m+3)

def passCopies (n : ℕ) (x : Tape) := repeatedMask true x n (false::protect x [])

theorem stencil_run (n : ℕ) (x t z u : Tape) :
    Stops stencil (.start,[false],protect x.reverse t,z,unary n ++ (false::u))
      (.done,protect x (passCopies n x),t,z,u) (stencilCost n x.length) := by
  have start : drive stencil 1 (.start,[false],protect x.reverse t,z,unary n ++ (false::u)) =
      some (.read false,protect [] [],protect x.reverse t,protect [] z,unary n ++ (false::u)) := rfl
  have one := stencil_one false x [] t z (unary n ++ (false::u))
  have rest := stencil_many n x (false::protect x []) t z u
  have g := stencil_shift x.reverse [] (passCopies n x) t z u
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  have last : Stops stencil (.again,passCopies n x,protect x.reverse t,z,false::u)
      (.done,protect x (passCopies n x),t,z,u) ((3*x.length+1)+1) := ⟨g.1,rfl⟩
  rw [show stencilCost n x.length =
    1+((6*x.length+2)+(n*(6*x.length+3)+((3*x.length+1)+1))) by unfold stencilCost; omega]
  exact stops_after start (stops_after one (stops_after rest last))

#print axioms stencil_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def countMasks := seqTable counter stencil (fun _ => StencilPC.start)

theorem stencil_count (c : Fin n) (x t u : Tape) :
    Stops countMasks (.inl .start,unary n,protect x.reverse t,wordBits (some c),u)
      (.inr .done,protect x (passCopies n x),t,wordBits (some c),candidates (List.finRange n) u)
      (countCost n (labelWidth n)+1+stencilCost n x.length) := by
  have a := counter_run n (wordBits (some c)) (protect x.reverse t) u
  dsimp only at a
  rw [show (wordBits (some c)).length = labelWidth n from field_length _ _,vertex_stream] at a
  exact seq_stops (q := stencil) (fun _ => StencilPC.start) a
    (stencil_run n x t (wordBits (some c)) (candidates (List.finRange n) u))

#print axioms stencil_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
