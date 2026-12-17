import CorrelationClustering.AstraDeviceNodeRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The nonrecursive exit returns the retained labels. At a large
packing the second trace resumes when the heavy labels are available. -/
theorem node_split (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    NodeBound read Z u grid.2 grid.1.2 tab codes b (sourceValue g.val)
      (xs.map (sourceValue labels.val)) K ∧
    SplitBound Q H grid.1.2 codes b (sourceValue g.val) (xs.map (sourceValue labels.val)) K := by
  intro k xs nd get d p u L m M f next grid raw tab codes b H Q g labels K
  obtain ⟨pre,eq,_⟩ := built_split hn read S B r depth countIn Z
  have pos : 0 < k := by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  have size := (maskLength all nd get S m u L k M).2
  rw [← sourceGrid_spec] at size
  have gl : grid.2.length = k := by
    simpa only [viewWork,List.length_map,grid] using size
  have post : SplitBound Q H grid.1.2 codes b (sourceValue g.val) (xs.map (sourceValue labels.val)) K :=
    split_bound grid.2 grid.1.2 tab Q H (sourceValue g.val) _ hn (gl.symm ▸ pos) eq
  exact ⟨node_run read Z u grid.2 grid.1.2 tab codes b (sourceValue g.val) _ K pre post,post⟩

#print axioms node_split
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Reserve both node traces with an initially empty caller suffix.
The large-branch continuation and its data transfers are separate. -/
theorem node_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 4*stageBudget G r + 6177628 * codeBudget G r : ℕ) : ℝ) ≤
      6177641 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 4*stageBudget G j + 6177628 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 6177632 * (binaryWork G j)^2 := by
    unfold cost
    split
    · have h := stage_budget G hn ‹4 ≤ j›
      have g := code_budget G hn ‹4 ≤ j›
      omega
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 6177632 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 4*stageBudget G r + 6177628 * codeBudget G r := if_pos hr
  rw [Nat.add_assoc,← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+6177632 = 6177641 by norm_num] at steps
  exact steps hn

#print axioms node_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
