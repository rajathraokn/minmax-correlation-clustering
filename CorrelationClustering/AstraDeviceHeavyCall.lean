import CorrelationClustering.AstraDeviceCallLeaf

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable {C : Type} [Fintype C]

def HeavyCall (p : Table C) (entry : C) (Q H U : Finset (Fin n))
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (g : Fin n → Fin n)
    (R : Tape → ℕ) :=
  1 < Q.card → ∀ z : Tape, ∃ i ≤ R z, ∃ c,
    Stops p (entry,decisionOut Q H U f b z [])
      (c,decisionOut Q H U f b z (returned true g (List.finRange n) [])) i

theorem heavy_leaf (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) (hn : 0 < n)
    (eq : 1 < Q.card → g = id) :
    HeavyCall callLeaf (.inl (.inl .start)) Q H U f b g
      (fun z => passBudget n+4*z.length) := by
  intro large z
  refine ⟨_,call_budget Q H U f b z hn,.inr .done,?_⟩
  rw [eq large,returned,if_pos rfl,List.map_id]
  exact call_leaf Q H U f b z

#print axioms heavy_leaf
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable {C : Type} [Fintype C]

def resumeCall (p : Table C) := seqTable p (returnSplit true)
  (fun _ => .inl (.inl (.inl (.inl (.inl .start)))))

theorem resume_call (p : Table C) (entry : C) (Q H U : Finset (Fin n))
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (g : Fin n → Fin n)
    (labels : List (Fin n)) (K : ℕ) (R : Tape → ℕ)
    (call : HeavyCall p entry Q H U f b g R)
    (post : ReturnSplitBound Q H U f b g labels K) (large : 1 < Q.card) (z : Tape) :
    ∃ i ≤ R z+1+returnCost (4*K+6*z.length),
      Stops (resumeCall p) (.inl entry,decisionOut Q H U f b z [])
        (.inr (.inr .done),[],z,[],writtenIds labels []) i := by
  obtain ⟨i,hi,c,h⟩ := call large z
  obtain ⟨j,hj,t,_⟩ := post z
  rw [decide_eq_true large] at t
  exact ⟨_,Nat.add_le_add (Nat.add_le_add_right hi 1) hj,
    seq_stops (q := returnSplit true)
      (fun _ => .inl (.inl (.inl (.inl (.inl .start))))) h t⟩

#print axioms resume_call
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
