import CorrelationClustering.AstraDeviceRepackMatrix

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def hasMatrix (a : NodeTask) :=
  UnitBox.wirePair (storageMatrix a.bs.length a.qs) (UnitBox.wireSplit a.t).2 = a.t

theorem repack_node (w : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) :
    hasMatrix (nodeTask w S B r K Z) := by
  have len : (packedMask S).length = n := by simp [packedMask]
  dsimp only [hasMatrix,nodeTask,suffixRest]
  rw [len,repack_matrix,← reply_pair,UnitBox.wire_split]

set_option maxHeartbeats 1500000 in
theorem repack_tree (B r s : ℕ) (S : Finset (Fin n)) (K Z : ℕ) (w : Query (Fin n)) :
    ∀ a ∈ taskTree B r s S K Z w, hasMatrix a := by
  induction s generalizing S K Z w with
  | zero => simp [taskTree]
  | succ s ih =>
    rw [taskTree]
    intro a ha
    split at ha
    · rw [List.mem_singleton] at ha
      exact ha.symm ▸ repack_node w S B r K Z
    · rcases List.mem_append.mp ha with h | h
      · obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp h
        obtain ⟨P,_,rfl⟩ := List.mem_map.mp hy
        exact ih P _ _ w a mem
      · split at h
        · exact ih _ _ _ _ a h
        · simp at h

theorem repack_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : ∀ a ∈ dispatchTasks db r h, hasMatrix a := by
  unfold dispatchTasks
  cases (searchDB db r h n le_rfl).1 with
  | none => simp
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz]
    simp only [hn,hz,if_false]
    exact repack_tree a.B r r (rootSet n) 1 (startWord n r).1.2 a.read

theorem repack_run (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ a ∈ runTasks G r, hasMatrix a := by
  exact @repack_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

#print axioms repack_node
#print axioms repack_tree
#print axioms repack_dispatch
#print axioms repack_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
