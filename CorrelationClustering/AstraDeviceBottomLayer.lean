import CorrelationClustering.AstraDeviceLayerMachine

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- A single table computes all labels of retainExecute at depth
one from the encoded grid, matrix and attachment inputs. The caller
suffix survives both packing branches and the final attachment. -/
theorem bottom_layer (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let nd := List.nodup_finRange n
    let get := (meterMatrix xs read).1
    let p := (scaleWord k Z).1
    let u := p.1
    let L := p.2.1
    let m := (count countIn Z).1
    let M := (thresholdWord B Z 0).1
    let f := fun P => retainExecute nd B k 0 P L L read
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    let K := layerBudget xs get S m u L k M
    let out := (retainExecute nd B k 1 S countIn Z read).1
    LayerBound callLeaf (.inl (.inl .start)) read Z grid.2 S grid.1.2 tab
      (sourceValue grid.1.1.val) (xs.map (sourceValue out.val))
      (fun z => 279*nodeCost read Z u K z) := by
  intro k xs nd get p u L m M f grid raw tab K out
  let d := fun i j => (get i j).1
  let next : RetainResume n := fun A qs tree =>
    let l := qs.toFinset.card
    retainExecute nd B k 0 A l p.2.2 (Mix.prepare xs read d tree l).1
  have budget : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  have run := bottom_hits hn read S B r countIn Z
  let codes := (retainCache nd grid.1.2 grid.2 f).1
  let b := blank (grid.2.map viewPass)
  let H := (heavyScan xs grid.1.2 codes b).1
  let Q := (indexedPack xs get u (enumerate xs H)).1.1
  let g := (retainBranch xs get H Q next).1
  let labels := (retainSplit nd codes b g).1
  let opt : Fitted n (Option (Fin n)) :=
    ⟨grid.1.1.val,grid.1.1.property.le.trans (retainSize nd)⟩
  have h := layer_machine callLeaf (.inl (.inl .start)) read Z k grid.2 S grid.1.2 tab
    opt labels K (fun z => 48*nodeCost read Z u K z) hn budget run
  have eq : (fun z => 48*nodeCost read Z u K z+231*nodeCost read Z u K z) =
      fun z => 279*nodeCost read Z u K z := by funext z; omega
  rw [← eq]
  exact h

#print axioms bottom_layer
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The mask, optional-label and dimension fields fit in one extra
node allowance. Only the external caller incurs the final linear term. -/
theorem bottom_allowance (read : Query (Fin n)) (S U : Finset (Fin n))
    (p : Fin n → Option (Fin n)) (Z u K : ℕ) (hn : 0 < n) (cap : passBudget n ≤ K) (z : Tape) :
    279*nodeCost read Z u K (layerSuffix S U p z) ≤
      558*nodeCost read Z u K []+2232*z.length := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have b : 3*n+1+(n*(2*labelWidth n+1)+(n+(2*labelWidth n+2))) ≤ passBudget n := by
    unfold passBudget
    nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^4)]
  have m : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [nodeCost,List.length_nil]
  rw [layer_suffix]
  omega

#print axioms bottom_allowance
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Reservation for the node work of bottom layers. This inequality
leaves construction of raw inputs and nested caller transport separate. -/
theorem bottom_layer_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 558*(4*stageBudget G r + 6177628 * codeBudget G r) : ℕ) : ℝ) ≤
      3447123678 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  obtain ⟨len,eq,bound,steps⟩ := node_rate G ε he q
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have h := steps hn
  change ((zTotal G r + 4*stageBudget G r + 6177628 * codeBudget G r : ℕ) : ℝ) ≤
    6177641 * ((n : ℝ)^(1600720/δ))^2 at h
  push_cast at h ⊢
  linarith [Nat.cast_nonneg (α := ℝ) (zTotal G r)]

#print axioms bottom_layer_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
