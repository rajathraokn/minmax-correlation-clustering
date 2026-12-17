import CorrelationClustering.AstraDeviceSiblingGridRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def framedSplit {C : Type} [Fintype C] (p : Table C) (entry : C) :=
  seqTable (optionalCall (returnSplit false)) (optionalCall (resumeCall p))
    (fun q => match q with
      | none => some (.inl entry)
      | some _ => none)

def splitEntry (r : Bool) : Option
    (((((ResumePC ⊕ HeavyPC) ⊕ ChoosePC) ⊕ KeySetup) ⊕ ((CountPC ⊕ ZipKeyPC) ⊕ Bool) ⊕ SeekKeyPC) ⊕ ReclaimPC) :=
  if r then none else some (.inl (.inl (.inl (.inl (.inl .start)))))

def FramedCall {C : Type} [Fintype C] (p : Table C) (entry : C) (Q H U : Finset (Fin n))
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (g : Fin n → Fin n)
    (z : Tape) (R : ℕ) :=
  1 < Q.card → ∃ i ≤ R, ∃ c, Stops p (entry,decisionOut Q H U f b z [])
    (c,decisionOut Q H U f b z (returned true g (List.finRange n) [])) i

theorem framed_split {C : Type} [Fintype C] (p : Table C) (entry : C) (Q H U : Finset (Fin n))
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (g : Fin n → Fin n)
    (labels : List (Fin n)) (K : ℕ) (z : Tape) (R : ℕ)
    (call : FramedCall p entry Q H U f b g z R)
    (post : ReturnSplitBound Q H U f b g labels K) :
    ∃ i ≤ R+2+returnCost (4*K+6*z.length), ∃ q,
      Stops (framedSplit p entry) (.inl (splitEntry (decide (1 < Q.card))),decisionOut Q H U f b z [])
        (q,[],z,[],writtenIds labels []) i := by
  obtain ⟨j,hj,t,_⟩ := post z
  by_cases large : 1 < Q.card
  · rw [decide_eq_true large] at t ⊢
    obtain ⟨i,hi,c,h⟩ := call large
    have r : Stops (resumeCall p) (.inl entry,decisionOut Q H U f b z [])
        (.inr (.inr .done),[],z,[],writtenIds labels []) (i+1+j) := seq_stops (q := returnSplit true)
      (fun _ => .inl (.inl (.inl (.inl (.inl .start))))) h t
    have skip : Stops (optionalCall (returnSplit false)) (none,decisionOut Q H U f b z [])
        (none,decisionOut Q H U f b z []) 0 := ⟨rfl,rfl⟩
    refine ⟨0+1+(i+1+j),by omega,.inr (some (.inr (.inr .done))),?_⟩
    exact seq_stops (p := optionalCall (returnSplit false)) (q := optionalCall (resumeCall p))
      (fun q => match q with | none => some (.inl entry) | some _ => none) skip (optional_stops r)
  · rw [decide_eq_false large] at t ⊢
    have skip : Stops (optionalCall (resumeCall p)) (none,[],z,[],writtenIds labels [])
        (none,[],z,[],writtenIds labels []) 0 := ⟨rfl,rfl⟩
    refine ⟨j+1+0,by omega,.inr none,?_⟩
    exact seq_stops (p := optionalCall (returnSplit false)) (q := optionalCall (resumeCall p))
      (fun q => match q with | none => some (.inl entry) | some _ => none) (optional_stops t) skip

theorem framed_small {C : Type} [Fintype C] (p : Table C) (entry : C) (Q H U : Finset (Fin n))
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (g : Fin n → Fin n)
    (z : Tape) (small : Q.card ≤ 1) : FramedCall p entry Q H U f b g z 0 := by
  intro large
  exact False.elim (Nat.not_lt.mpr small large)

#print axioms framed_split
#print axioms framed_small
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
