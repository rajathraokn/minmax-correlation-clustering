import CorrelationClustering.AstraDeviceTouchFinal

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite
variable {C : Type} [Fintype C]

set_option synthInstance.maxSize 512 in
def layerMachine (q : Table C) (entry : C) := seqTable (nodeHits q entry) returnTouch
  (fun _ => .inl (.inl (.inl (.inl (.inl .start)))))

set_option synthInstance.maxSize 512 in
def LayerBound (q : Table C) (entry : C) (read : Query (Fin n)) (Z : ℕ)
    (ps : List (GridPass n)) (S U : Finset (Fin n)) (tab : RetainTable n)
    (p : Fin n → Option (Fin n)) (ids : List (Fin n)) (B : Tape → ℕ) :=
  ∀ z : Tape,
    let w := layerSuffix S U p z
    let start := (unary n,scaleTape Z,wordBits (n := n) none,
      protect (recordStream ps U tab w).reverse (matrixInput read))
    ∃ i ≤ B w, Stops (layerMachine q entry) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))))),start)
      (.inr (.inr .done),[],z,[],writtenIds ids []) i ∧
      ∀ j d, drive (layerMachine q entry) j (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 17*B w

set_option synthInstance.maxSize 512 in
theorem layer_machine (q : Table C) (entry : C) (read : Query (Fin n)) (Z k : ℕ)
    (ps : List (GridPass n)) (S U : Finset (Fin n)) (tab : RetainTable n)
    (p : Fitted n (Option (Fin n))) (f : Fitted n (Fin n)) (K : ℕ) (A : Tape → ℕ)
    (hn : 0 < n) (cap : passBudget n ≤ K)
    (pre : HitBound q entry read Z k ps S U tab
      ((List.finRange n).map (sourceValue f.val)) A) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let u := (scaleWord k Z).1.1
    let labels := (retainFinal (List.nodup_finRange n) get S U u p f).1
    LayerBound q entry read Z ps S U tab (sourceValue p.val)
      (xs.map (sourceValue labels.val)) (fun w => A w+231*nodeCost read Z u K w) := by
  intro xs get u labels
  unfold LayerBound
  intro z w start
  let B := A w+231*nodeCost read Z u K w
  obtain ⟨i,hi,h,space⟩ := pre (optionFeed (sourceValue p.val) z)
  obtain ⟨l,hl,g⟩ := touch_final get S U u p f z hn
  have finish := seq_stops (q := returnTouch)
    (fun _ => .inl (.inl (.inl (.inl (.inl .start))))) h g
  have lim := layer_touch_cost read S U (sourceValue p.val) Z u K cap z
  have cost : i+1+l ≤ B := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add hi ((Nat.add_le_add_left hl 1).trans lim)
  have init : tapeSize ((),start) ≤ 13*B :=
    (space 0 _ rfl).2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  refine ⟨_,cost,finish,fun j d e => ?_⟩
  obtain ⟨le,peak⟩ := stops_space finish e
  exact ⟨le,peak.trans ((Nat.add_le_add init (Nat.mul_le_mul_left 4 cost)).trans
    (show 13*B+4*B ≤ 17*B by omega))⟩

#print axioms layer_machine
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
