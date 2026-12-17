import CorrelationClustering.AstraDeviceSplitResult

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The finite machine stops at the branch decision. Given its continuation,
the subsequent scan computes the actual retained representative list. -/
theorem staged_split (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n)) (m Z L r M : ℕ)
    (f : Finset (Fin n) → Retained n) (next : RetainResume n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    let codes := (retainCache (List.nodup_finRange n) grid.1.2 grid.2 f).1
    let b := blank (grid.2.map viewPass)
    let H := (heavyScan xs grid.1.2 codes b).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    let g := (retainBranch xs get H Q next).1
    let rows := splitRows (decide (1 < Q.card)) codes b (sourceValue g.val)
    let labels := (retainSplit (List.nodup_finRange n) codes b g).1
    let K := layerBudget xs get S m u L k M
    StagedBound read Z u (sourceRecords grid.2 grid.1.2 tab) grid.1.2 codes b ((5*n+16)*K) ∧
      (bitAnswers rows).map Prod.fst = xs.map (sourceValue labels.val) ∧
      ((bitAnswers rows).map Prod.snd).sum ≤ K := by
  intro k xs get u grid raw tab codes b H Q g rows labels K
  refine ⟨(staged_driver hn read S m Z L r M f).2,?_⟩
  have pos : 0 < k := by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  have size := (maskLength all (List.nodup_finRange n) get S m u L k M).2
  rw [← sourceGrid_spec] at size
  have gl : grid.2.length = k := by
    simpa only [viewWork,List.length_map,grid] using size
  exact split_result grid.2 grid.1.2 tab get u next (gl.symm ▸ pos)

#print axioms staged_split
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Include an extra codeBudget for scanning the stored split keys.
Their construction and continuation execution remain separate. -/
theorem split_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + stageBudget G r + 6177618 * codeBudget G r : ℕ) : ℝ) ≤
      6177628 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then stageBudget G j + 6177618 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 6177619 * (binaryWork G j)^2 := by
    unfold cost
    split
    · have h := stage_budget G hn ‹4 ≤ j›
      have g := code_budget G hn ‹4 ≤ j›
      omega
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 6177619 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = stageBudget G r + 6177618 * codeBudget G r := if_pos hr
  rw [Nat.add_assoc,← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+6177619 = 6177628 by norm_num] at steps
  exact steps hn

#print axioms split_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
