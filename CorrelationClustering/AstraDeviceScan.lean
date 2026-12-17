import CorrelationClustering.AstraDeviceCompare
import CorrelationClustering.AstraListKeys

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem stops_after {Q : Type} [Fintype Q] {p : Table Q} {c d e : Config Q} {i j : ℕ}
    (h : drive p i c = some d) (g : Stops p d e j) : Stops p c e (i+j) := by
  exact ⟨(drive_join p h j).trans g.1,g.2⟩

#print axioms stops_after
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- The suffix can contain arbitrary caller data. The scan halts with
both inputs intact and both work stacks empty, even after an early hit. -/
theorem scan_bound (key : Tape) (rows : List Tape) (s v : Tape)
    (width : ∀ y ∈ rows, y.length = key.length) :
    let a := packedSeen key rows
    let t := framed id rows ++ s
    ∃ k ≤ 4*a.2 + v.length + 2,
      Stops lookup (.seek,key,t,[],v) (.halt a.1,key,v.reverse ++ t,[],[]) k := by
  induction rows generalizing v with
  | nil => exact ⟨v.length+2,by simp [packedSeen],lookup_empty key s v⟩
  | cons y ys ih =>
    have len := width y (by simp)
    let rest := framed id ys ++ s
    let back := y.reverse ++ (true::v)
    have h := lookup_record key y rest v len
    have eq : back.reverse ++ rest = v.reverse ++ (framed id (y::ys) ++ s) := by
      simp [back,rest,framed]
    have start : framed id (y::ys) ++ s = true::(y ++ rest) := by simp [framed,rest]
    by_cases hit : y = key
    · rw [if_pos hit] at h
      have g := stops_after h (restore_table true key rest back)
      rw [eq] at g
      refine ⟨2*key.length+3+(back.length+1),?_,?_⟩
      · simp only [packedSeen,if_pos hit,back,List.length_append,List.length_reverse,List.length_cons]
        omega
      · simp only [packedSeen,if_pos hit,start] at g ⊢
        exact g
    · rw [if_neg hit] at h
      obtain ⟨j,b,g⟩ := ih back (fun x hx => width x (by simp [hx]))
      have a := stops_after h g
      change Stops lookup _ (Phase.halt (packedSeen key ys).1,key,back.reverse ++ rest,[],[]) _ at a
      rw [eq] at a
      refine ⟨2*key.length+3+j,?_,?_⟩
      · simp only [packedSeen,if_neg hit,back,List.length_append,List.length_reverse,List.length_cons] at b ⊢
        omega
      · simp only [packedSeen,if_neg hit,start] at a ⊢
        exact a

#print axioms scan_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_lookup {n : ℕ} (P : Finset (Fin n)) (ps : List (Finset (Fin n))) (s : Tape) :
    let key := packedMask P
    let rows := ps.map packedMask
    let t := framed id rows ++ s
    ∃ k ≤ 4 * (ps.length*(n+1)) + 2,
      Stops lookup (.seek,key,t,[],[]) (.halt (decide (P ∈ ps)),key,t,[],[]) k := by
  intro key rows t
  have width : ∀ y ∈ rows, y.length = key.length := by
    intro y hy
    obtain ⟨Q,_,rfl⟩ := List.mem_map.mp hy
    simp [packedMask,key]
  obtain ⟨k,b,h⟩ := scan_bound key rows s [] width
  obtain ⟨eq,cap⟩ := packedSeen_spec P ps
  have hit : (packedSeen key rows).1 = decide (P ∈ ps) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact eq
  rw [hit] at h
  refine ⟨k,b.trans ?_,h⟩
  simp only [List.length_nil,Nat.add_zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 cap) _

#print axioms mask_lookup
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- An actual machine lookup in the table emitted by the class-list writer.
The table is supplied encoded. Its construction is a separate subproblem. -/
theorem stored_lookup {n : ℕ} {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S P : Finset (Fin n)) (m u L k M : ℕ) (s : Tape) :
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let t := framed id (listJobKeys xs grid.1.2 grid.2).1.2 ++ s
    let ps := layerSets xs get S m u L k M
    ∃ j ≤ 4 * (n*(n+1)) + 2,
      Stops lookup (.seek,packedMask P,t,[],[])
        (.halt (decide (P ∈ ps)),packedMask P,t,[],[]) j := by
  intro grid t ps
  have rows := congrArg Prod.snd (listLayerKeys_spec all nd get S m u L k M).1
  change (listJobKeys xs grid.1.2 grid.2).1.2 = ps.map packedMask at rows
  obtain ⟨j,b,h⟩ := mask_lookup P ps s
  have len : ps.length ≤ n := by
    obtain ⟨_,_,cap,_⟩ := retainJobs_spec all nd get S m u L k M
    unfold ps layerSets
    rw [← sourceGrid_spec,(distinct_spec _).1]
    exact (List.dedup_sublist _).length_le.trans (cap.trans (retainSize nd))
  refine ⟨j,b.trans ?_,?_⟩
  · gcongr
  · unfold t
    rw [rows]
    exact h

#print axioms stored_lookup
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
