import CorrelationClustering.AstraRetainMarks
import CorrelationClustering.AstraPackedKeys

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem retainJobs_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let a := sourceJobs xs grid.1.2 grid.2
    let j := jobs xs grid.1.2 (grid.2.map viewPass)
    a.1 = j ∧ a.2 ≤ jobCap xs.length ∧ j.length ≤ xs.length ∧ grid.2.length = k := by
  have len := retainSize nd
  obtain ⟨e,b⟩ := sourceGridJobs_spec all nd len get S m u L k M
  rw [(chargedJobs_spec all nd get S m u L k M).1,← sourceGrid_spec] at e
  obtain ⟨j,l⟩ := maskLength all nd get S m u L k M
  rw [← sourceGrid_spec] at j l
  simp only [viewWork,List.length_map] at l
  exact ⟨e,b,j,l⟩

#print axioms retainJobs_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def retainCache {xs : List (Fin n)} (nd : xs.Nodup) (U : Finset (Fin n))
    (ps : List (SourcePass n xs.length))
    (f : Finset (Fin n) → Retained n) :=
  let raw := sourceJobs xs U ps
  let keys := packedDistinct raw.1
  let tab := keys.1.map (fun p => (p,f p))
  let codes := retainCodes nd U ps tab
  (codes.1,raw.2 + keys.2 + codes.2,(tab.map (fun t => t.2.2)).sum)

theorem retainCache_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    {f : Finset (Fin n) → Retained n} {g : Finset (Fin n) → Result (Fin n)}
    (h : ∀ p, (retainView (f p)).1 = (g p).1) :
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let a := retainCache nd grid.1.2 grid.2 f
    a.1 = (runJobs xs grid.1.2 (grid.2.map viewPass) g).1 ∧
    a.2.1 ≤ jobCap xs.length + xs.length^2*maskCap xs.length + k*codesFee xs.length ∧
    a.2.2 = ((layerSets xs get S m u L k M).map (fun p => (f p).2)).sum := by
  intro grid a
  let raw := sourceJobs xs grid.1.2 grid.2
  let keys := packedDistinct raw.1
  let tab := keys.1.map (fun p => (p,f p))
  obtain ⟨eq,b,jl,pl⟩ := retainJobs_spec all nd get S m u L k M
  have len : raw.1.length ≤ xs.length := (congrArg List.length eq).le.trans jl
  obtain ⟨same,dedup⟩ := packedDistinct_spec all raw.1 len
  obtain ⟨de,_⟩ := distinct_spec raw.1
  have tl : tab.length ≤ xs.length := by
    rw [List.length_map]
    exact (congrArg List.length (same.trans de)).le.trans ((List.dedup_sublist _).length_le.trans len)
  obtain ⟨code,cost⟩ := retainCodes_spec all nd grid.1.2 grid.2 tab tl
  rw [pl] at cost
  refine ⟨code.trans ?_,Nat.add_le_add (Nat.add_le_add b dedup) cost,?_⟩
  · unfold tab keys
    rw [same]
    simp only [projectChildren,List.map_map,Function.comp_def]
    change (codeTable xs grid.1.2 (grid.2.map viewPass)
      (wordLookup (distinctCount raw.1).1 (fun P => retainView (f P)))).1 = _
    rw [wordLookup_eq _ h]
    unfold raw
    rw [eq]
    rfl
  · change (tab.map (fun t => t.2.2)).sum = _
    unfold tab keys
    rw [same]
    unfold raw
    rw [eq]
    simp only [layerSets,← sourceGrid_spec,viewWork,viewPass,grid,List.map_map,Function.comp_def]

#print axioms retainCache_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem retainCache_length {xs : List (Fin n)} (nd : xs.Nodup) (U : Finset (Fin n))
    (ps : List (SourcePass n xs.length)) (f : Finset (Fin n) → Retained n) (v : Fin n) :
    ((retainCache nd U ps f).1 v).length = (blank (ps.map viewPass)).length := by
  simp only [retainCache,retainCodes,retainRow,blank,List.length_map]

#print axioms retainCache_length
end CorrelationClustering.Astra.Exec.Bits.Radial
