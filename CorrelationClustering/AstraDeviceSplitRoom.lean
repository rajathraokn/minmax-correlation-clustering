import CorrelationClustering.AstraDeviceSplitMachine

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem written_length (xs : List (Fin n)) (v : Tape) :
    (writtenIds xs v).length = xs.length*(2*labelWidth n+1)+v.length := by
  induction xs generalizing v with
  | nil => simp [writtenIds]
  | cons i xs ih =>
    rw [writtenIds,ih,protect_length,List.length_cons,Nat.succ_mul xs.length,wordBits,field_length]
    omega

#print axioms written_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def decisionSize (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z v : Tape) :=
  tapeSize ((),decisionOut Q H U f b z v)

theorem decision_size (r : Bool) (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) (z : Tape) :
    decisionSize Q H U f b z (returned r g (List.finRange n) []) ≤
      (gridTape f).length+6*n+2*labelWidth n+3+z.length+n*(2*labelWidth n+1) := by
  have flags : (splitFlags U f b).length ≤ n*(1+2)+1 := by
    have h := framed_length (fun i => [decide (f i = b),maskBit U i]) (List.finRange n) 2
      (fun _ _ => le_rfl)
    rw [List.length_finRange] at h
    exact h
  have v : (returned r g (List.finRange n) []).length ≤ n*(2*labelWidth n+1) := by
    cases r <;> simp [returned,written_length]
  simp only [decisionSize,tapeSize,decisionOut,List.length_reverse,protect_length,List.length_append,
    show (packedMask Q).length = n by simp [packedMask],show (packedMask H).length = n by simp [packedMask],
    heavyWidth,unary,List.length_replicate,List.length_cons]
  omega

#print axioms decision_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem choose_bill (r : Bool) (f : Fin n → List (Mark (Fin n))) (xs : List (Fin n)) :
    intakeCost f xs + choices r f xs ≤
      6*(framed codeTape (xs.map f)).length+xs.length*(6*labelWidth n+11) := by
  induction xs with
  | nil => simp [intakeCost,choices,framed]
  | cons i xs ih =>
    have h := heavy_cost (f i)
    simp only [intakeCost,choices,List.map_cons,List.sum_cons,framed,List.length_cons,
      List.length_append,Nat.succ_mul xs.length] at ih ⊢
    cases r <;> simp only [chooseTime,Bool.false_eq_true,if_false,if_true] at ih ⊢ <;> omega

#print axioms choose_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
