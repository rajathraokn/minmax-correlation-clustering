import CorrelationClustering.AstraDeviceChildHandoff

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite
variable {C : Type} [Fintype C]

set_option synthInstance.maxSize 512 in
def childLayer (q : Table C) (entry : C) :=
  seqTable (layerMachine q entry) childWire (fun _ => .inl (.inl .count))

set_option synthInstance.maxSize 512 in
def ChildBound (q : Table C) (entry : C) (read : Query (Fin n)) (Z : ℕ)
    (ps : List (GridPass n)) (S U : Finset (Fin n)) (tab : RetainTable n)
    (p : Fin n → Option (Fin n)) (s : Retained n) (B : Tape → ℕ) :=
  ∀ (prev : RetainTable n) (z : Tape),
    let w := layerSuffix S U p (childTail S prev z)
    let start := (unary n,scaleTape Z,wordBits (n := n) none,
      protect (recordStream ps U tab w).reverse (matrixInput read))
    ∃ i ≤ B w, Stops (childLayer q entry) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))))),start)
      (.inr (.inr .done),[],blocksFeed (childBlocks (prev ++ [(S,s)])) z,[],[]) i ∧
      ∀ j d, drive (childLayer q entry) j (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 21*B w

set_option synthInstance.maxSize 512 in
theorem child_layer (q : Table C) (entry : C) (read : Query (Fin n)) (Z : ℕ)
    (ps : List (GridPass n)) (S U : Finset (Fin n)) (tab : RetainTable n)
    (p : Fin n → Option (Fin n)) (s : Retained n) (B : Tape → ℕ)
    (hn : 0 < n) (rows : AnswerRows (List.finRange n) s.1)
    (pre : LayerBound q entry read Z ps S U tab p
      ((List.finRange n).map (sourceValue s.1.val)) B) :
    ChildBound q entry read Z ps S U tab p s (fun w => B w+passBudget n) := by
  intro prev z w start
  obtain ⟨i,le,run,space⟩ := pre (childTail S prev z)
  have joined := seq_stops (q := childWire) (fun _ => .inl (.inl .count)) run
    (child_handoff S prev s z hn rows)
  have cap : i+1+childWireTime n ≤ B w+passBudget n := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add le (child_wire_budget n hn)
  refine ⟨_,cap,joined,fun j d e => ?_⟩
  obtain ⟨small,peak⟩ := stops_space joined e
  have init := (space 0 _ rfl).2
  change tapeSize (_,start) ≤ 17*B w at init
  simp only [tapeSize,liftCfg] at init peak
  dsimp only [start,w] at init peak cap ⊢
  exact ⟨small,peak.trans (by omega)⟩

#print axioms child_layer
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
