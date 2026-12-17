import CorrelationClustering.AstraDeviceHeavy

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem heavy_bits (x y v : Tape) :
    passBits (x ++ y) v = passBits y (passBits x v) := by
  induction x generalizing v with
  | nil => rfl
  | cons d x ih => exact ih _

#print axioms heavy_bits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def blankBit (xs : List (Mark (Fin n))) := xs.all Option.isNone

def heavyCost : List (Mark (Fin n)) → ℕ
  | [] => 5
  | none::xs => 4+heavyCost xs
  | some _::xs => 4+(3*(2*labelWidth n)+2+heavyCost xs)

theorem heavy_row (xs : List (Mark (Fin n))) (b u : Bool) (a t z v : Tape) :
    let s := unary (2*labelWidth n) ++ (false::z)
    drive heavyTable (heavyCost xs) (.row b,a,codeTape xs ++ t,s,false::u::v) =
      some (.next,true::u::(b && blankBit xs)::passBits (codeTape xs) a,t,s,v) := by
  intro s
  induction xs generalizing a b with
  | nil => cases b <;> rfl
  | cons d xs ih =>
    cases d with
    | none =>
      have h : drive heavyTable 4 (.row b,a,codeTape (none::xs) ++ t,s,false::u::v) =
          some (.row b,true::false::true::true::a,codeTape xs ++ t,s,false::u::v) := rfl
      rw [heavyCost,drive_join _ h]
      exact ih b _
    | some p =>
      let w := markBits p
      let q := true::true::true::true::a
      have len : w.length = 2*labelWidth n := by
        simp only [w,markBits,List.length_append,wordBits,field_length]; omega
      have h : drive heavyTable 4
          (.row b,a,true::true::(w ++ (codeTape xs ++ t)),s,false::u::v) =
          some (.field,q,w ++ (codeTape xs ++ t),s,false::u::v) := rfl
      have g := heavy_payload w q (codeTape xs ++ t) z (u::v)
      dsimp only at g
      rw [len] at g
      have e : codeTape (some p::xs) = true::true::(w ++ codeTape xs) := rfl
      rw [heavyCost,e,List.cons_append,List.cons_append,List.append_assoc,
        drive_join _ h,drive_join _ g,passBits,passBits,heavy_bits]
      have m := ih false (passBits w q)
      simp only [blankBit,List.all_cons,Option.isNone_some,Bool.false_and,Bool.and_false] at m ⊢
      exact m

#print axioms heavy_row
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def heavyRecord (xs : List (Mark (Fin n))) (u : Bool) (a : Tape) :=
  true::u::blankBit xs::protect (codeTape xs).reverse a

theorem heavy_one (xs : List (Mark (Fin n))) (u : Bool) (a t z v : Tape) :
    let s := unary (2*labelWidth n) ++ (false::z)
    drive heavyTable (1+heavyCost xs)
      (.next,a,true::(codeTape xs ++ t),s,u::v) =
      some (.next,heavyRecord xs u a,t,s,v) := by
  intro s
  have h := heavy_row xs true u (false::a) t z v
  dsimp only at h
  rw [Bool.true_and,pass_bits] at h
  rw [Nat.add_comm]
  exact h

#print axioms heavy_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem heavy_undo (xs : List (Mark (Fin n))) (u : Bool) (a t z v : Tape) :
    drive heavyTable (2*(codeTape xs).length+5) (.undo,heavyRecord xs u a,t,z,v) =
      some (.undo,a,true::(codeTape xs ++ t),true::blankBit xs::u::z,(u && blankBit xs)::v) := by
  have h := heavy_unframe (codeTape xs).reverse t a (true::blankBit xs::u::z)
    ((u && blankBit xs)::v)
  rw [List.reverse_reverse,List.length_reverse] at h
  rw [show 2*(codeTape xs).length+5 = (2*(codeTape xs).length+1)+4 by omega]
  exact h

#print axioms heavy_undo
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
