import CorrelationClustering.AstraDeviceGateChild

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

set_option maxHeartbeats 1500000 in
theorem weave_tree (B r s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    ∀ a ∈ taskTree B r s S K Z w, ∃ w S B K Z, a = nodeTask (n := n) w S B r K Z := by
  induction s generalizing S K Z w with
  | zero => simp [taskTree]
  | succ s ih =>
    rw [taskTree]
    intro a ha
    split at ha
    · rw [List.mem_singleton] at ha
      exact ⟨w,S,B,K,Z,ha⟩
    · rcases List.mem_append.mp ha with h | h
      · obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp h
        obtain ⟨P,_,rfl⟩ := List.mem_map.mp hy
        exact ih P _ _ w a mem
      · split at h
        · exact ih _ _ _ _ a h
        · simp at h

theorem weave_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : ∀ a ∈ dispatchTasks db r h, ∃ w S B K Z, a = nodeTask (n := n) w S B r K Z := by
  unfold dispatchTasks
  cases (searchDB db r h n le_rfl).1 with
  | none => simp
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz]
    simp only [hn,hz,if_false]
    exact weave_tree a.B r r (rootSet n) 1 (startWord n r).1.2 a.read

theorem weave_run (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ a ∈ runTasks G r, ∃ w S B K Z, a = nodeTask (n := n) w S B r K Z := by
  exact @weave_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

#print axioms weave_tree
#print axioms weave_dispatch
#print axioms weave_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
