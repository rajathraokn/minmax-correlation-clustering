import CorrelationClustering.AstraMaskJobs
import CorrelationClustering.AstraWordLayer

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem maskLength {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let grid := (indexedGrid xs get S m u L k M).1.1.1
    (jobs xs grid.1.2 grid.2).length ≤ xs.length ∧ grid.2.length = k := by
  intro grid
  let U := grid.1.2
  let T := (indexedLight xs get U (256*u) M).1
  have count (ps : List (Pass (Fin n))) :
      (jobs xs U ps).length = (ps.map (fun p => p.2.card)).sum := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [jobs,List.flatMap_cons,List.length_append,List.length_map,Words.enumerate_length all nd]
      exact congrArg (p.2.card + ·) ih
  have rounds (j : ℕ) (V : Finset (Fin n)) :
      (indexedCover xs get U L k j V).1.1.1.length = j := by
    induction j generalizing V with
    | zero => rfl
    | succ j ih => rw [indexedCover,List.length_cons,ih]
  exact ⟨(count grid.2).le.trans ((coverMass xs get U L k k T).trans (Ratio.size_bound all T)),
    rounds k T⟩

#print axioms maskLength
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskCache (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (f : Finset (Fin n) → Result (Fin n)) :=
  let raw := meterJobs xs U ps (fun p => tapeLabel p.1)
  let keys := maskDistinct xs raw.1
  let tab := keys.1.map (fun p => (p,f p))
  let codes := maskCodes xs U ps tab
  (codes.1,raw.2 + keys.2 + codes.2,(tab.map (fun t => t.2.2)).sum)

theorem maskCache_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    {f g : Finset (Fin n) → Result (Fin n)} (h : ∀ p, (f p).1 = (g p).1) :
    let grid := (indexedGrid xs get S m u L k M).1.1.1
    let a := maskCache xs grid.1.2 grid.2 f
    a.1 = (runJobs xs grid.1.2 grid.2 g).1 ∧
    a.2.1 ≤ jobCap xs.length + xs.length^2*maskCap xs.length + k*(xs.length * entryCap xs.length) ∧
    a.2.2 = ((layerSets xs get S m u L k M).map (fun p => (f p).2)).sum := by
  intro grid a
  let raw := tapeJobs xs get S m u L k M
  let keys := maskDistinct xs raw.1
  let tab := keys.1.map (fun p => (p,f p))
  obtain ⟨eq,b⟩ := tapeJobs_spec all nd get S m u L k M
  obtain ⟨jl,pl⟩ := maskLength all nd get S m u L k M
  have len : raw.1.length ≤ xs.length := (congrArg List.length eq).le.trans jl
  obtain ⟨same,price⟩ := maskDistinct_spec all raw.1
  obtain ⟨de,dc⟩ := distinct_spec raw.1
  have tl : tab.length ≤ xs.length := by
    rw [List.length_map]
    exact (congrArg List.length (same.trans de)).le.trans ((List.dedup_sublist _).length_le.trans len)
  obtain ⟨code,cost⟩ := maskCodes_spec all nd grid.1.2 grid.2 tab tl
  have dedup := price.trans (Nat.mul_le_mul_right _ (dc.trans (Nat.pow_le_pow_left len 2)))
  rw [pl] at cost
  obtain ⟨out,_,recFee⟩ := wordCache_spec all nd get S m u L k M h
  refine ⟨code.trans ?_,Nat.add_le_add (Nat.add_le_add b dedup) cost,?_⟩
  · unfold tab keys
    rw [same]
    exact out
  · change (tab.map (fun t => t.2.2)).sum = _
    unfold tab keys
    rw [same]
    exact recFee

#print axioms maskCache_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
