import CorrelationClustering.AstraDeviceReturnNode

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Both exits return the split representatives on stack four and
restore the caller on stack two. A large packing needs a continuation. -/
theorem return_bound (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r depth countIn Z : ℕ) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let nd := List.nodup_finRange n
    let get := (meterMatrix xs read).1
    let d := fun i j => (get i j).1
    let p := (scaleWord k Z).1
    let u := p.1
    let L := p.2.1
    let m := (count countIn Z).1
    let M := (thresholdWord B Z depth).1
    let f := fun P => retainExecute nd B k depth P L L read
    let next : RetainResume n := fun A qs tree =>
      let l := qs.toFinset.card
      retainExecute nd B k depth A l p.2.2 (Mix.prepare xs read d tree l).1
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    let codes := (retainCache (List.nodup_finRange n) grid.1.2 grid.2 f).1
    let b := blank (grid.2.map viewPass)
    let H := (heavyScan xs grid.1.2 codes b).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    let g := (retainBranch xs get H Q next).1
    let labels := (retainSplit (List.nodup_finRange n) codes b g).1
    let K := layerBudget xs get S m u L k M
    ReturnNodeBound read Z u grid.2 grid.1.2 tab codes b
      (xs.map (sourceValue labels.val)) K ∧
    ReturnSplitBound Q H grid.1.2 codes b (sourceValue g.val) (xs.map (sourceValue labels.val)) K := by
  intro k xs nd get d p u L m M f next grid raw tab codes b H Q g labels K
  obtain ⟨pre,post⟩ := node_split hn read S B r depth countIn Z
  have len : (xs.map (sourceValue labels.val)).length = n := by simp [xs]
  exact ⟨return_node read Z u grid.2 grid.1.2 tab codes b (sourceValue g.val) _ K len pre,
    return_split Q H grid.1.2 codes b (sourceValue g.val) _ K len post⟩

#print axioms return_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem return_bill {a b T : ℕ} (h : a+b ≤ T) (pos : 2 ≤ T) :
    returnCost a + returnCost b ≤ 23*T := by
  unfold returnCost
  omega

#print axioms return_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- A reservation for the two traces including index reclamation.
The continuation and recursive storage allowance remain separate. -/
theorem return_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 23*(4*stageBudget G r + 6177628 * codeBudget G r) : ℕ) : ℝ) ≤
      142085743 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  obtain ⟨len,eq,bound,steps⟩ := node_rate G ε he q
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have h := steps hn
  change ((zTotal G r + 4*stageBudget G r + 6177628 * codeBudget G r : ℕ) : ℝ) ≤
    6177641 * ((n : ℝ)^(1600720/δ))^2 at h
  push_cast at h ⊢
  linarith [Nat.cast_nonneg (α := ℝ) (zTotal G r)]

#print axioms return_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
