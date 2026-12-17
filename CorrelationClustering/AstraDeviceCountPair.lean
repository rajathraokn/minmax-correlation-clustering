import CorrelationClustering.AstraDeviceCountTurn

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def countBlock (n Z : ℕ) (v : Tape) :=
  countFrame (List.replicate 7 false ++ Bits.field Z.size Z)
    (countFrame (Bits.field n.size n) v)

theorem count_scale (Z : ℕ) (a t z v : Tape) :
    Stops countProgram (.inl .next,false::a,t,z,
      countFrame (List.replicate 7 false ++ Bits.field Z.size Z) v)
      (.inr (true,true),false::(unary (128*Z) ++ false::a),t,z,v)
      (countTicks (Z.size+7) (128*Z)) := by
  rw [← count_shift]
  have h : 128*Z < 2^(Z.size+7) := by
    rw [add_comm,pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp le_rfl) (by decide : 0 < 128)
  exact count_clean _ _ h a t z v

def countPair := seqTable (turnTable false countProgram) (turnTable true countProgram)
  (fun _ => .inl .next)

def countWork (n Z : ℕ) := countTicks (Z.size+7) (128*Z)+1+countTicks n.size n

theorem count_pair (n Z : ℕ) (a t z v : Tape) :
    Stops countPair (.inl (.inl .next),a,false::t,false::z,countBlock n Z v)
      (.inr (.inr (true,true)),a,false::(unary (128*Z) ++ false::t),
        false::(unary n ++ false::z),v) (countWork n Z) := by
  have g := count_redirect false (count_scale Z t a (false::z) (countFrame (Bits.field n.size n) v))
  have h := count_redirect true (count_clean n.size n (Nat.size_le.mp le_rfl)
    z (false::(unary (128*Z) ++ false::t)) a v)
  exact seq_stops (q := turnTable true countProgram) (fun _ => .inl .next) g h

def countInput (cs : List (Fin n)) (qs : List RadiusQuery) (Z : ℕ) (t z v : Tape) : Four Tape :=
  (false::signDens qs,false::protect (writtenIds cs [false]).reverse t,
    false::z,countBlock n Z (factorHeads qs (false::v)))

theorem count_batch (cs : List (Fin n)) (qs : List RadiusQuery) (k Z : ℕ) (t z v : Tape) :
    Stops countPair (.inl (.inl .next),countInput cs qs Z t z v)
      (.inr (.inr (true,true)),factorInput cs qs (scaleWord k Z).1.1 t z v)
      (countWork n Z) := by
  rw [scaleWord_eq]
  exact count_pair n Z _ _ _ _

#print axioms count_scale
#print axioms count_pair
#print axioms count_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
