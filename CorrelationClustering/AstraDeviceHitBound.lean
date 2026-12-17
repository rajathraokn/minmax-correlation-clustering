import CorrelationClustering.AstraDeviceHitCost

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite
variable {C : Type} [Fintype C]

def nodeHits (p : Table C) (entry : C) := seqTable (closeNode p entry) savedHits
  (fun _ => .inl (.inl (.inl (.inl .labels))))

set_option synthInstance.maxSize 512 in
def HitBound (p : Table C) (entry : C) (read : Query (Fin n)) (Z k : ℕ)
    (ps : List (GridPass n)) (S U : Finset (Fin n)) (tab : RetainTable n)
    (ids : List (Fin n)) (B : Tape → ℕ) :=
  let get := (meterMatrix (List.finRange n) read).1
  let u := (scaleWord k Z).1.1
  ∀ w : Tape,
    let z := hitSuffix S U w
    let start := (unary n,scaleTape Z,wordBits (n := n) none,
      protect (recordStream ps U tab z).reverse (matrixInput read))
    ∃ i ≤ B z, Stops (nodeHits p entry) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))),start)
      (.inr (.inr (.inr .done)),[],hitMask U (hitSet get S U u),w ++ (writtenIds ids []).reverse,[]) i ∧
      ∀ j d, drive (nodeHits p entry) j (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 13*B z

set_option synthInstance.maxSize 512 in
theorem hit_bound (p : Table C) (entry : C) (read : Query (Fin n)) (Z k : ℕ)
    (ps : List (GridPass n)) (S U : Finset (Fin n)) (tab : RetainTable n)
    (ids : List (Fin n)) (K : ℕ) (A : Tape → ℕ)
    (hn : 0 < n) (len : ids.length = n) (cap : passBudget n ≤ K)
    (pre : ClosedNode p entry read Z ps U tab ids A) :
    HitBound p entry read Z k ps S U tab ids
      (fun z => A z+4*nodeCost read Z (scaleWord k Z).1.1 K z) := by
  unfold HitBound
  intro get u w z start
  let B := A z+4*nodeCost read Z u K z
  obtain ⟨i,hi,⟨q,h⟩,space⟩ := pre z
  obtain ⟨l,hl,g⟩ := hit_saved read S U Z k w (writtenIds ids [])
  have finish := seq_stops (q := savedHits) (fun _ => .inl (.inl (.inl (.inl .labels)))) h g
  have limit := hit_cost read Z u K z ids hn len cap
  have cost : i+1+l ≤ B := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add hi ((Nat.add_le_add_left hl 1).trans limit)
  have init : tapeSize ((),start) ≤ 9*B :=
    (space 0 _ rfl).2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  refine ⟨_,cost,finish,fun j d e => ?_⟩
  obtain ⟨le,peak⟩ := stops_space finish e
  exact ⟨le,peak.trans ((Nat.add_le_add init (Nat.mul_le_mul_left 4 cost)).trans
    (show 9*B+4*B ≤ 13*B by omega))⟩

#print axioms hit_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
