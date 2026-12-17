import CorrelationClustering.AstraDeviceDeliver

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem grid_output_bill (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (hn : 0 < n) (pos : 0 < ps.length) :
    5*(gridTape (retainCodes (List.nodup_finRange n) U ps tab).1).length+6 ≤
      passBudget n * ps.length := by
  let f := (retainCodes (List.nodup_finRange n) U ps tab).1
  have h := framed_length codeTape ((List.finRange n).map f) (ps.length*(2+2*(n+1))+1)
    (by
      intro w hw
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
      exact code_width ps U tab i)
  rw [List.length_map,List.length_finRange] at h
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left 5 h) 6).trans
  generalize ps.length = k at pos ⊢
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  unfold passBudget
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

#print axioms grid_output_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def gridCall := callString readGrid

def CallBound (x : Tape) (f : Fin n → List (Mark (Fin n))) (k : ℕ) :=
  ∃ i ≤ 6177611*k, ∀ a t z v : Tape,
    let start := (Sum.inl (β := DeliverPC) (Guard.start (readStart x).1),protect x a,false::t,false::z,false::v)
    Stops gridCall start (.inr .done,a,gridTape f ++ t,z,v) i ∧
    ∀ j d, drive gridCall j start = some d →
      j ≤ i ∧ tapeSize d ≤ a.length+t.length+z.length+v.length+24710450*k

theorem grid_call {x : Tape} {f : Fin n → List (Mark (Fin n))} {k : ℕ}
    (h : SourceBound x f k) (out : 5*(gridTape f).length+6 ≤ k) :
    CallBound x f k := by
  obtain ⟨len,i,time,run,_⟩ := h
  refine ⟨5*i+5*(gridTape f).length+6,by omega,?_⟩
  intro a t z v start
  have g : Stops gridCall start (.inr .done,a,gridTape f ++ t,z,v)
      (5*i+5*(gridTape f).length+6) :=
    deliver_call (p := readGrid) (q := (readStart x).1) (r := .inr (.inr (.inr .next)))
      (x := x) (y := gridTape f) run a t z v
  refine ⟨g,fun j d e => ?_⟩
  obtain ⟨le,size⟩ := stops_space g e
  have sz : tapeSize start ≤ a.length+t.length+z.length+v.length+6*k := by
    simp only [start,tapeSize,protect_length,List.length_cons]
    omega
  exact ⟨le,size.trans (by omega)⟩

#print axioms grid_call
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem grid_return (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L r M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 =
      (codeTable xs grid.1.2 (grid.2.map viewPass) (childView (projectChildren tab))).1 ∧
    CallBound (sourceRecords grid.2 grid.1.2 tab)
      (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1
      ((5*n+16)*layerBudget xs get S m u L k M) := by
  intro k xs grid raw tab
  obtain ⟨eq,h⟩ := source_driver hn get S m u L r M f
  have pos : 0 < k := by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  have size := (maskLength all (List.nodup_finRange n) get S m u L k M).2
  rw [← sourceGrid_spec] at size
  have gl : grid.2.length = k := by
    simpa only [viewWork,List.length_map,grid] using size
  refine ⟨eq,grid_call h ?_⟩
  exact (grid_output_bill grid.2 grid.1.2 tab hn (gl.symm ▸ pos)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

#print axioms grid_return
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for the grid including the return to a caller. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem grid_return_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 6177611 * codeBudget G r : ℕ) : ℝ) ≤
      6177620 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 6177611 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 6177611 * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact Nat.mul_le_mul_left 6177611 (code_budget G hn ‹4 ≤ j›)
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 6177611 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 6177611 * codeBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+6177611 = 6177620 by norm_num] at steps
  exact steps hn

#print axioms grid_return_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
