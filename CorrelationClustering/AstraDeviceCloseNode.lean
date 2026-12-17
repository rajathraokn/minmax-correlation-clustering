import CorrelationClustering.AstraDeviceHeavyCall

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite
variable {C : Type} [Fintype C]

def closeNode (p : Table C) (entry : C) := seqTable returnNode (optionalCall (resumeCall p))
  (fun q => match q with
    | .inr none => some (.inl entry)
    | _ => none)

def ClosedNode (p : Table C) (entry : C) (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (labels : List (Fin n)) (A : Tape → ℕ) :=
  ∀ z : Tape,
    let start := (unary n,scaleTape Z,wordBits (n := n) none,
      protect (recordStream ps U tab z).reverse (matrixInput read))
    let state := savedTapes read Z z
    ∃ i ≤ A z, (∃ q, Stops (closeNode p entry) (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))),start)
      (q,[],state,[],writtenIds labels []) i) ∧
      ∀ j d, drive (closeNode p entry) j (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 9*A z

def closeCost (T R : ℕ) := returnCost T + 1 + (R+1+returnCost T)

/-- A finite continuation suffices for a single uninterrupted trace.
Only the large exit enters the continuation. -/
theorem close_node (p : Table C) (entry : C) (read : Query (Fin n)) (Z u : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (labels : List (Fin n)) (K : ℕ)
    (g : Fin n → Fin n) (R : Tape → ℕ)
    (pre : ReturnNodeBound read Z u ps U tab f b labels K) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let H := (heavyScan xs U f b).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    HeavyCall p entry Q H U f b g R → ReturnSplitBound Q H U f b g labels K →
      ClosedNode p entry read Z ps U tab labels
        (fun z => closeCost (nodeCost read Z u K z) (R (savedTapes read Z z))) := by
  intro xs get H Q call post
  unfold ClosedNode
  intro z start state
  let T := nodeCost read Z u K z
  let A := closeCost T (R state)
  obtain ⟨i,hi,run,space⟩ := pre z
  have init : tapeSize ((),start) ≤ 5*A :=
    (space 0 _ rfl).2.trans (Nat.mul_le_mul_left _ (by unfold A closeCost T; omega))
  by_cases large : 1 < Q.card
  · rw [if_pos large] at run
    obtain ⟨l,hl,gone⟩ := resume_call p entry Q H U f b g labels K R call post large state
    have finish := seq_stops (p := returnNode) (q := optionalCall (resumeCall p))
      (fun q => match q with
    | .inr none => some (.inl entry)
    | _ => none) run (optional_stops gone)
    have cap : 4*K+6*state.length ≤ T := (Nat.le_add_left _ _).trans (node_cost read Z u K z)
    have cost : i+1+l ≤ A := by
      change i ≤ returnCost T at hi
      unfold A closeCost returnCost
      unfold returnCost at hi hl
      omega
    refine ⟨_,cost,⟨_,finish⟩,fun j d e => ?_⟩
    obtain ⟨le,peak⟩ := stops_space finish e
    exact ⟨le,peak.trans ((Nat.add_le_add init (Nat.mul_le_mul_left 4 cost)).trans
      (show 5*A+4*A ≤ 9*A by omega))⟩
  · rw [if_neg large] at run
    have skip : Stops (optionalCall (resumeCall p)) (none,[],state,[],writtenIds labels [])
        (none,[],state,[],writtenIds labels []) 0 := ⟨rfl,rfl⟩
    have finish := seq_stops (p := returnNode) (q := optionalCall (resumeCall p))
      (fun q => match q with
    | .inr none => some (.inl entry)
    | _ => none) run skip
    have cost : i+1+0 ≤ A := by unfold A closeCost T; omega
    refine ⟨_,cost,⟨_,finish⟩,fun j d e => ?_⟩
    obtain ⟨le,peak⟩ := stops_space finish e
    exact ⟨le,peak.trans ((Nat.add_le_add init (Nat.mul_le_mul_left 4 cost)).trans
      (show 5*A+4*A ≤ 9*A by omega))⟩

#print axioms close_node
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
