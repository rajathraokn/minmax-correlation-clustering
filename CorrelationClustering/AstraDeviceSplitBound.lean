import CorrelationClustering.AstraDeviceSplitCharge

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def SplitBound (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) (labels : List (Fin n)) (K : ℕ) :=
  let r := decide (1 < Q.card)
  let rows := splitRows r f b g
  ∀ z : Tape,
    let start := decisionOut Q H U f b z (returned r g (List.finRange n) [])
    let T := 4*K+6*z.length
    ∃ i ≤ T,
      Stops (splitMachine r) (.inl (.inl (.inl (.inl .start))),start)
        (.inr (.inr .done),[],keyIndex rows [],writtenIds labels z.reverse,[]) i ∧
      ∀ j d, drive (splitMachine r) j (.inl (.inl (.inl (.inl .start))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 5*T

theorem split_bound (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (Q H : Finset (Fin n)) (g : Fin n → Fin n) (labels : List (Fin n))
    (hn : 0 < n) (pos : 0 < ps.length) :
    let f := (retainCodes (List.nodup_finRange n) U ps tab).1
    let b := blank (ps.map viewPass)
    let rows := splitRows (decide (1 < Q.card)) f b g
    (bitAnswers rows).map Prod.fst = labels →
      SplitBound Q H U f b g labels (passBudget n * ps.length) := by
  intro f b rows eq z start T
  let r := decide (1 < Q.card)
  have len (i) : (f i).length = b.length := by
    simp only [f,b,retainCodes,retainRow,blank,List.length_map]
  obtain ⟨i,hi,h⟩ := split_machine r Q H U f g (ps.map viewPass) len z
  have cap := split_charge ps U tab Q H r g z hn pos
  change (bitAnswers (splitRows r f (blank (ps.map viewPass)) g)).map Prod.fst = labels at eq
  rw [eq] at h
  have bill : i+decisionSize Q H U f b z (returned r g (List.finRange n) []) ≤ T :=
    (Nat.add_le_add_right hi _).trans cap
  refine ⟨i,by omega,h,fun j d e => ?_⟩
  obtain ⟨le,size⟩ := stops_space h e
  change tapeSize d ≤ decisionSize Q H U f b z (returned r g (List.finRange n) [])+4*i at size
  exact ⟨le,by omega⟩

#print axioms split_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem split_saved (read : Query (Fin n)) (Z : ℕ) (z : Tape) :
    6*(savedTapes read Z z).length+1 ≤ 3*stageTime read Z+6*z.length := by
  simp only [savedTapes,protect_length,stageTime]
  omega

#print axioms split_saved
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
