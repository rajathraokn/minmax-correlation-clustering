import CorrelationClustering.AstraDeviceForestValid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rootSet (n : ℕ) := (List.finRange n).toFinset

def dispatchTasks [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :=
  match (searchDB db r h n le_rfl).1 with
  | none => []
  | some a =>
    if n = 0 then [] else if a.B = 0 then [] else
    taskTree a.B r r (rootSet n) 1 (startWord n r).1.2 a.read

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem forest_dispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :
    let tasks := dispatchTasks db r h
    tasks.map nodeCut = dispatchCuts db r h ∧
      ∀ a ∈ tasks, nodeValid depthBundle (.inl (.inl .first)) a ∧ 0 < a.D := by
  dsimp only [dispatchTasks,dispatchCuts]
  cases (searchDB db r h n le_rfl).1 with
  | none => simp
  | some a =>
    by_cases hn : n = 0
    · simp [hn]
    by_cases hz : a.B = 0
    · simp [hz]
    simp only [hn,hz,if_false,startCuts,List.length_finRange]
    have le : 1 ≤ n + (startWord n r).1.2 := by omega
    exact ⟨forest_cut a.B r r (rootSet n) 1 (startWord n r).1.2 a.read le,forest_valid (by omega) a.B r r (rootSet n) 1 (startWord n r).1.2 a.read le⟩

def runTasks (G : SignedGraph (Fin n)) (r : ℕ) :=
  @dispatchTasks n (binaryEq n) (reload G r).1 r (reload_aligned G r)

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem forest_run (G : SignedGraph (Fin n)) (r : ℕ) :
    let tasks := runTasks G r
    (tasks.map nodeCut).sum = runSlice G r ∧
      ∀ a ∈ tasks, nodeValid depthBundle (.inl (.inl .first)) a ∧ 0 < a.D := by
  have g := @forest_dispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)
  have f := @dispatch_cuts n (binaryEq n) (reload G r).1 r (reload_aligned G r)
  exact ⟨(congrArg List.sum g.1).trans f.1,g.2⟩

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem forest_machine (G : SignedGraph (Fin n)) (r : ℕ) :
    let tm := tmTable depthBundle (.inl (.inl .first))
    ∀ a ∈ runTasks G r, nodeCap a ≤ 87734246*a.D ∧
      Nonempty (Turing.TM2OutputsInTime tm (nodeWord a) (some a.y) (93217639*a.D)) := by
  intro tm a ha
  have h := ((forest_run G r).2 a ha).1
  exact ⟨h.1,bundle_output h.2⟩

#print axioms forest_dispatch
#print axioms forest_run
#print axioms forest_machine
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
