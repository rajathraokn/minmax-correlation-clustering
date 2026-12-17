import CorrelationClustering.AstraDevicePackReturn

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 2048 in
def branchFinish := seqTable runBranch (guardTable packReturn)
  (fun c => .start (.inl (c.isSome,.inl (.inl (.inl (.inl (.inl .start)))))))

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3200000 in
theorem branch_finish (hn : 0 < n) (read : Query (Fin n)) (B r Z K : ℕ)
    (Q H S U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (p : Fitted n (Option (Fin n))) (lab : Fitted n (Fin n)) (z : Tape) (cap : passBudget n ≤ K) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let u := (scaleWord k Z).1.1
    let w := layerSuffix S U (sourceValue p.val) z
    let state := savedTapes read Z w
    let flag := decide (1 < Q.card)
    let out := (retainFinal (List.nodup_finRange n) get S U u p lab).1
    let g := (retainBranch xs get H Q (parentNext read B r Z)).1
    let arg := branchArg read Q H B r Z
    let start := sealTapes (decisionOut Q H U f b state []) arg.1
    let F := returnCost (4*K+6*state.length)+235*nodeCost read Z u K w
    ReturnSplitBound Q H U f b (sourceValue g.val) (xs.map (sourceValue lab.val)) K →
    ∃ i ≤ arg.2+1+(5*F+2),
      Stops branchFinish (.inl (branchEntry flag),start)
        (.inr (.done (.inr (.inr (.inr .done)))),sealTapes
          ([],z,[],writtenIds (xs.map (sourceValue out.val)) []) []) i := by
  intro k xs get u w state flag out g arg start F post
  let d := decisionOut Q H U f b state []
  obtain ⟨i,hi,c,h,e⟩ := run_branch hn read Q H B r Z (protect d.1 []) (protect d.2.1 [])
    (protect d.2.2.1 [])
  obtain ⟨j,hj,t⟩ := pack_return hn read Z k K Q H S U f b (sourceValue g.val) p lab z cap post
  have lift := boxed_stops ([],[],[],[]) t
  change c.isSome = flag at e
  have he : Stops (guardTable packReturn)
      (.start (.inl (c.isSome,.inl (.inl (.inl (.inl (.inl .start)))))),
        sealTapes (decisionOut Q H U f b state (returned flag (sourceValue g.val) xs [])) [])
      (.done (.inr (.inr (.inr .done))),sealTapes
        ([],z,[],writtenIds (xs.map (sourceValue out.val)) []) []) (5*j+2) := by
    rw [e]
    exact lift
  refine ⟨i+1+(5*j+2),Nat.add_le_add (Nat.add_le_add_right hi 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hj) 2),?_⟩
  exact seq_stops (q := guardTable packReturn)
    (fun s => .start (.inl (s.isSome,.inl (.inl (.inl (.inl (.inl .start))))))) h he

#print axioms branch_finish
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
