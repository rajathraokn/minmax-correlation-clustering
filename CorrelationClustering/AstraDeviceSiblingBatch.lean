import CorrelationClustering.AstraDeviceSiblingSingle

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 1024 in
def siblingMachine := siblingProgram singleChild (.inl .start)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 3600000 in
theorem sibling_batch (hn : 0 < n) (read : Query (Fin n)) (B r countIn Z : ℕ) (z : Tape)
    (ds : List (Finset (Fin n))) (len : ds.length ≤ n) :
    let T := siblingBudget (siblingFee read B r countIn Z z) (passBudget n + z.length) ds
    let start := siblingFeed (siblingArgs read B r countIn Z) ds z
    ∃ i ≤ T, Stops siblingMachine (.inl (.inr false),start)
        (.inr .back,[],blocksFeed (childBlocks (ds.map (siblingValue read B r countIn Z))) z,[],[]) i ∧
      ∀ j d, drive siblingMachine j (.inl (.inr false),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 9*T := by
  exact sibling_program singleChild (.inl .start) (siblingArgs read B r countIn Z)
    (siblingValue read B r countIn Z) (siblingAcc z) (siblingFee read B r countIn Z z)
    n (passBudget n + z.length) (sibling_acc hn z)
    (sibling_single hn read B r countIn Z z) ds len

#print axioms sibling_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
