import CorrelationClustering.AstraDeviceSheetSuffix

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

set_option maxHeartbeats 1500000 in
theorem sheet_node (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    ∃ b, sheetValid (nodeTask w S B r K Z) b := by
  exact sheet_suffix w S B r Z _ _ _ rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 1500000 in
theorem sheet_tree (B r s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    ∀ a ∈ taskTree B r s S K Z w, ∃ b, sheetValid a b := by
  induction s generalizing S K Z w with
  | zero => simp [taskTree]
  | succ s ih =>
    rw [taskTree]
    intro a ha
    split at ha
    · rw [List.mem_singleton] at ha
      exact ha.symm ▸ sheet_node w S B r K Z
    · rcases List.mem_append.mp ha with h | h
      · obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp h
        obtain ⟨P,_,rfl⟩ := List.mem_map.mp hy
        exact ih P _ _ w a mem
      · split at h
        · exact ih _ _ _ _ a h
        · simp at h

theorem sheet_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : ∀ a ∈ dispatchTasks db r h, ∃ b, sheetValid a b := by
  unfold dispatchTasks
  cases (searchDB db r h n le_rfl).1 with
  | none => simp
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz]
    simp only [hn,hz,if_false]
    exact sheet_tree a.B r r (rootSet n) 1 (startWord n r).1.2 a.read

theorem sheet_run (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ a ∈ runTasks G r, ∃ b, sheetValid a b := by
  exact @sheet_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

#print axioms sheet_node
#print axioms sheet_tree
#print axioms sheet_dispatch
#print axioms sheet_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
