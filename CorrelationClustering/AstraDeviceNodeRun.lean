import CorrelationClustering.AstraDeviceNodeMachine

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def NodeBound (read : Query (Fin n)) (Z u : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) (labels : List (Fin n)) (K : ℕ) :=
  let xs := List.finRange n
  let get := (meterMatrix xs read).1
  let H := (heavyScan xs U f b).1
  let Q := (indexedPack xs get u (enumerate xs H)).1.1
  ∀ z : Tape,
    let start := (unary n,scaleTape Z,wordBits (n := n) none,
      protect (recordStream ps U tab z).reverse (matrixInput read))
    let state := savedTapes read Z z
    let T := nodeCost read Z u K z
    ∃ i ≤ T,
      (if 1 < Q.card then
        Stops nodeMachine (.inl (.inl (.inl (.inl (.inl .start)))),start)
          (.inr none,decisionOut Q H U f b state []) i
      else
        Stops nodeMachine (.inl (.inl (.inl (.inl (.inl .start)))),start)
          (.inr (some (.inr (.inr .done))),[],keyIndex (splitRows false f b g) [],
            writtenIds labels state.reverse,[]) i) ∧
      ∀ j d, drive nodeMachine j (.inl (.inl (.inl (.inl (.inl .start)))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 9*T

theorem node_run (read : Query (Fin n)) (Z u : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) (labels : List (Fin n)) (K : ℕ)
    (pre : BuiltBound read Z u ps U tab f b ((5*n+16)*K)) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let H := (heavyScan xs U f b).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    SplitBound Q H U f b g labels K → NodeBound read Z u ps U tab f b g labels K := by
  intro xs get H Q post z start state T
  obtain ⟨i,bnd,h,space⟩ := pre z
  have cap := node_cost read Z u K z
  have a := (space 0 _ rfl).2
  have s : tapeSize ((),start) ≤ 5*T := a.trans
    (Nat.mul_le_mul_left 5 ((Nat.le_add_right _ 1).trans ((Nat.le_add_right _ _).trans cap)))
  by_cases large : 1 < Q.card
  · rw [decide_eq_true large] at h
    have skip : Stops (optionalCall (splitMachine false)) (none,decisionOut Q H U f b state [])
        (none,decisionOut Q H U f b state []) 0 := ⟨rfl,rfl⟩
    have run := seq_stops (p := builtGrid) (q := optionalCall (splitMachine false))
      (fun q => match q with
    | .inr (.inr (.inr (.inr (.inr (.done false))))) =>
      some (.inl (.inl (.inl (.inl .start))))
    | _ => none) h skip
    have cost : i+1+0 ≤ T := (Nat.add_le_add (Nat.add_le_add_right bnd 1)
      (Nat.zero_le _)).trans cap
    refine ⟨_,cost,by rw [if_pos large]; exact run,fun j d e => ?_⟩
    obtain ⟨le,size⟩ := stops_space run e
    exact ⟨le,size.trans ((Nat.add_le_add s (Nat.mul_le_mul_left 4 cost)).trans (by omega))⟩
  · obtain ⟨l,bl,sr,_⟩ := post state
    rw [decide_eq_false large] at h sr
    have run := seq_stops (p := builtGrid) (q := optionalCall (splitMachine false))
      (fun q => match q with
    | .inr (.inr (.inr (.inr (.inr (.done false))))) =>
      some (.inl (.inl (.inl (.inl .start))))
    | _ => none) h (optional_stops sr)
    have cost : i+1+l ≤ T := (Nat.add_le_add (Nat.add_le_add_right bnd 1) bl).trans cap
    refine ⟨_,cost,by rw [if_neg large]; exact run,fun j d e => ?_⟩
    obtain ⟨le,size⟩ := stops_space run e
    exact ⟨le,size.trans ((Nat.add_le_add s (Nat.mul_le_mul_left 4 cost)).trans (by omega))⟩

#print axioms node_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
