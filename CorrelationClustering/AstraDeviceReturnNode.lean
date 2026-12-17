import CorrelationClustering.AstraDeviceReturnSplit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def returnNode := seqTable nodeMachine (optionalCall reclaim)
  (fun q => match q with
    | .inr (some _) => some .next
    | _ => none)

def ReturnNodeBound (read : Query (Fin n)) (Z u : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (labels : List (Fin n)) (K : ℕ) :=
  let xs := List.finRange n
  let get := (meterMatrix xs read).1
  let H := (heavyScan xs U f b).1
  let Q := (indexedPack xs get u (enumerate xs H)).1.1
  ∀ z : Tape,
    let start := (unary n,scaleTape Z,wordBits (n := n) none,
      protect (recordStream ps U tab z).reverse (matrixInput read))
    let state := savedTapes read Z z
    let T := returnCost (nodeCost read Z u K z)
    ∃ i ≤ T,
      (if 1 < Q.card then
        Stops returnNode (.inl (.inl (.inl (.inl (.inl (.inl .start))))),start)
          (.inr none,decisionOut Q H U f b state []) i
      else
        Stops returnNode (.inl (.inl (.inl (.inl (.inl (.inl .start))))),start)
          (.inr (some .done),[],state,[],writtenIds labels []) i) ∧
      ∀ j d, drive returnNode j (.inl (.inl (.inl (.inl (.inl (.inl .start))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 5*T

theorem return_node (read : Query (Fin n)) (Z u : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) (labels : List (Fin n)) (K : ℕ)
    (len : labels.length = n) (h : NodeBound read Z u ps U tab f b g labels K) :
    ReturnNodeBound read Z u ps U tab f b labels K := by
  unfold ReturnNodeBound
  intro xs get H Q z start state T
  obtain ⟨i,hi,run,space⟩ := h z
  have init : tapeSize ((),start) ≤ T := (space 0 _ rfl).2.trans (by unfold T returnCost; omega)
  by_cases large : 1 < Q.card
  · rw [if_pos large] at run
    have skip : Stops (optionalCall reclaim) (none,decisionOut Q H U f b state [])
        (none,decisionOut Q H U f b state []) 0 := ⟨rfl,rfl⟩
    have finish := seq_stops (p := nodeMachine) (q := optionalCall reclaim)
      (fun q => match q with
    | .inr (some _) => some .next
    | _ => none) run skip
    have cost : i+1+0 ≤ T := by unfold T returnCost; omega
    refine ⟨_,cost,by rw [if_pos large]; exact finish,fun j d e => ?_⟩
    obtain ⟨le,peak⟩ := stops_space finish e
    exact ⟨le,peak.trans ((Nat.add_le_add init (Nat.mul_le_mul_left 4 cost)).trans (by omega))⟩
  · rw [if_neg large] at run
    let rows := splitRows false f b g
    have eq : rows.length = labels.length := by simp [rows,splitRows,len]
    have finish := seq_stops (p := nodeMachine) (q := optionalCall reclaim)
      (fun q => match q with
    | .inr (some _) => some .next
    | _ => none) run (optional_stops (reclaim_run rows labels state eq))
    have cost : i+1+reclaimTime rows labels state ≤ T :=
      return_cost hi (space i _ run.1).2 (reclaim_time rows labels state)
    refine ⟨_,cost,by rw [if_neg large]; exact finish,fun j d e => ?_⟩
    obtain ⟨le,peak⟩ := stops_space finish e
    exact ⟨le,peak.trans ((Nat.add_le_add init (Nat.mul_le_mul_left 4 cost)).trans (by omega))⟩

#print axioms return_node
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
