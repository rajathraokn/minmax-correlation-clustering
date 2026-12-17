import CorrelationClustering.AstraDevicePrepareGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

abbrev CompactPC := Gather (Gather PreparedPC)
def compactGrid : Table CompactPC := gather preparedCodes (.inr .next)

def CompactGrid (s : Fin n → Four Tape) (v : Fin n → List (Mark (Fin n))) (i : ℕ) :=
  Stops compactGrid (.inr .next,gridFeed s) (.inr .next,[],gridTape v,[],[]) i

theorem prep_table (s : Fin n → Four Tape) (v : Fin n → List (Mark (Fin n)))
    (i : Fin n → ℕ) (h : ∀ c, PrepWritten (s c) (v c) (i c)) :
    CompactGrid s v (∑ c, gatherCost (s c) (i c) [] (codeTape (v c))) := by
  have g := gather_list preparedCodes (.inr .next) s (fun _ => true) (fun _ => [])
    (fun c => codeTape (v c)) (.inr .next) i h (List.finRange n) [] [] []
  have all : (List.finRange n).toFinset = Finset.univ := by ext; simp
  simp only [List.filter_true,List.nil_append,← List.sum_toFinset _ (List.nodup_finRange n),all] at g
  have eq (cs : List (Fin n)) :
      framed id (cs.map fun c => codeTape (v c)) = framed codeTape (cs.map v) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg (fun t => true :: (codeTape (v c) ++ t)) ih
  rw [eq] at g
  exact ⟨g,rfl⟩

#print axioms prep_table
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem prep_write (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (pos : 0 < ps.length) (i : Fin n → ℕ)
    (h : ∀ c, PrepWritten (compactRow ps U tab c) ((retainCodes (List.nodup_finRange n) U ps tab).1 c) (i c)) :
    ∃ k ≤ passBudget n * ps.length + 5*(∑ c, i c),
      CompactGrid (compactRow ps U tab) (retainCodes (List.nodup_finRange n) U ps tab).1 k := by
  let s := compactRow ps U tab
  let v := (retainCodes (List.nodup_finRange n) U ps tab).1
  let b := fun c => gatherCost (s c) (i c) [] (codeTape (v c))
  refine ⟨_,?_,prep_table s v i h⟩
  apply (pass_sum i b (ps.length*(126*(n+2)^3)) 0 (fun c => by
    simpa only [zero_mul,add_zero,b,s,v,gatherCost,compactRow,rowFeed,codeFeed,feed_base] using grid_item ps U tab pos c (i c))).trans
  exact le_of_eq (by unfold passBudget; ring)

#print axioms prep_write
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- One start and halt for all retained codes. Each pass and centre
uses one copy of each mask and one common pool, without the list of
per-centre arguments or any precomputed active keys. -/
theorem prep_whole (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) (hk : 0 < k)
    (f : Finset (Fin n) → Retained n) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    ∃ j ≤ 1235521*((5*n+16)*layerBudget xs get S m u L k M),
      CompactGrid (compactRow grid.2 grid.1.2 tab)
        (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 j := by
  intro xs grid raw tab
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  have size := (maskLength all (List.nodup_finRange n) get S m u L k M).2
  rw [← sourceGrid_spec] at size
  have gl : grid.2.length = k := by
    simpa only [viewWork,List.length_map,grid] using size
  obtain ⟨i,r,b⟩ := prep_grid get S m u L k M f
  obtain ⟨j,cost,run⟩ := prep_write grid.2 grid.1.2 tab (gl.symm ▸ hk) i r
  let a := layerBudget xs get S m u L k M
  refine ⟨j,cost.trans ?_,run⟩
  change a + 5*(∑ c, i c) ≤ 1235521*((5*n+16)*a)
  change (∑ c, i c) ≤ 4*(5*n+16)*(61776*a) at b
  nlinarith [Nat.zero_le (n*a),Nat.zero_le a]

#print axioms prep_whole
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem prep_driver (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L r M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    ∃ j ≤ 1235521*((5*n+16)*layerBudget xs get S m u L k M),
      CompactGrid (compactRow grid.2 grid.1.2 tab)
        (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 j := by
  intro k
  have pos : 0 < k := by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _
  exact prep_whole get S m u L k M pos f

#print axioms prep_driver
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for the grid including input replication. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem prep_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 1235521 * codeBudget G r : ℕ) : ℝ) ≤
      1235530 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 1235521 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 1235521 * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact Nat.mul_le_mul_left 1235521 (code_budget G hn ‹4 ≤ j›)
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 1235521 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 1235521 * codeBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+1235521 = 1235530 by norm_num] at steps
  exact steps hn

#print axioms prep_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
