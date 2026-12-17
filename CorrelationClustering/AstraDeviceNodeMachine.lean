import CorrelationClustering.AstraDeviceSplitBound

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

/-- Dispatch on the finite decision state. A large packing returns
control to the caller. A small packing finishes with no continuation. -/
def nodeMachine := seqTable builtGrid (optionalCall (splitMachine false))
  (fun q => match q with
    | .inr (.inr (.inr (.inr (.inr (.done false))))) =>
      some (.inl (.inl (.inl (.inl .start))))
    | _ => none)

def nodeCost (read : Query (Fin n)) (Z u K : ℕ) (z : Tape) :=
  let get := (meterMatrix (List.finRange n) read).1
  4*stageTime read Z+1+(matrixTime get u+1)+6177628*((5*n+16)*K)+8*z.length

theorem node_cost (read : Query (Fin n)) (Z u K : ℕ) (z : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    stageTime read Z+1+(matrixTime get u+1)+6177627*((5*n+16)*K)+2*z.length+1+
      (4*K+6*(savedTapes read Z z).length) ≤ nodeCost read Z u K z := by
  intro get
  have b := split_saved read Z z
  have c : 4*K ≤ (5*n+16)*K := Nat.mul_le_mul_right _ (by omega)
  dsimp only [nodeCost,get]
  omega

#print axioms node_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
