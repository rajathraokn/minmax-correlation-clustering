import CorrelationClustering.AstraFlagTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def chargedJobs (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) :=
  let grid := indexedGrid xs get S m u L k M
  meterJobs xs grid.1.1.1.1.2 grid.1.1.1.2 (fun p => chargedLabel p.1)

theorem chargedJobs_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let grid := indexedGrid xs get S m u L k M
    let a := chargedJobs xs get S m u L k M
    a.1 = jobs xs grid.1.1.1.1.2 grid.1.1.1.2 ∧ a.2 ≤ jobCap xs.length := by
  intro grid a
  let U := grid.1.1.1.1.2
  let T := (indexedLight xs get U (256*u) M).1
  obtain ⟨e,b⟩ := meterJobs_spec all nd U grid.1.1.1.2 (fun p => chargedLabel p.1)
    ((n+2)^8) (fun _ _ x => chargedLabel_spec _ x)
  refine ⟨e,b.trans ?_⟩
  have hn : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have s : n.size ≤ xs.length := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have t := (coverMass xs get U L k k T).trans (Ratio.size_bound all T)
  apply Nat.mul_le_mul t
  have u' := Ratio.size_bound all U
  unfold vertexFee
  gcongr

#print axioms chargedJobs_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def flagCache (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (f : Finset (Fin n) → Result (Fin n)) :=
  let raw := meterJobs xs U ps (fun p => chargedLabel p.1)
  let keys := maskDistinct xs raw.1
  let tab := keys.1.map (fun p => (p,f p))
  let codes := flagCodes xs U ps tab
  (codes.1,raw.2 + keys.2 + codes.2,(tab.map (fun t => t.2.2)).sum)

theorem flagCache_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    {f g : Finset (Fin n) → Result (Fin n)} (h : ∀ p, (f p).1 = (g p).1) :
    let grid := (indexedGrid xs get S m u L k M).1.1.1
    let a := flagCache xs grid.1.2 grid.2 f
    a.1 = (runJobs xs grid.1.2 grid.2 g).1 ∧
    a.2.1 ≤ jobCap xs.length + xs.length^2*maskCap xs.length + k*codesFee xs.length ∧
    a.2.2 = ((layerSets xs get S m u L k M).map (fun p => (f p).2)).sum := by
  intro grid a
  let raw := chargedJobs xs get S m u L k M
  let keys := maskDistinct xs raw.1
  let tab := keys.1.map (fun p => (p,f p))
  obtain ⟨eq,b⟩ := chargedJobs_spec all nd get S m u L k M
  obtain ⟨jl,pl⟩ := maskLength all nd get S m u L k M
  have len : raw.1.length ≤ xs.length := (congrArg List.length eq).le.trans jl
  obtain ⟨same,price⟩ := maskDistinct_spec all raw.1
  obtain ⟨de,dc⟩ := distinct_spec raw.1
  have tl : tab.length ≤ xs.length := by
    rw [List.length_map]
    exact (congrArg List.length (same.trans de)).le.trans ((List.dedup_sublist _).length_le.trans len)
  obtain ⟨code,cost⟩ := flagCodes_spec all nd grid.1.2 grid.2 tab tl
  have dedup := price.trans (Nat.mul_le_mul_right _ (dc.trans (Nat.pow_le_pow_left len 2)))
  rw [pl] at cost
  refine ⟨code.trans ?_,Nat.add_le_add (Nat.add_le_add b dedup) cost,?_⟩
  · unfold tab keys
    rw [same]
    change (codeTable xs grid.1.2 grid.2 (wordLookup (distinctCount raw.1).1 f)).1 = _
    rw [wordLookup_eq _ h]
    unfold raw
    rw [eq]
    rfl
  · change (tab.map (fun t => t.2.2)).sum = _
    unfold tab keys
    rw [same]
    unfold raw
    rw [eq]
    simp only [layerSets,grid,List.map_map,Function.comp_def]

#print axioms flagCache_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def chargedBranch (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S Q : Finset (Fin n)) (next : Resume (Fin n)) :=
  if 1 < Q.card then
    let t := tapeTree xs get Q
    let z := next S (enumerate xs Q) t.1
    (z.1,t.2+treeCommands xs get Q,z.2)
  else (rep xs (fun _ => ()),0,0)

theorem chargedBranch_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (S Q : Finset (Fin n)) {next old : Resume (Fin n)}
    (h : ∀ A qs tree, (next A qs tree).1 = (old A qs tree).1) :
    let b := chargedBranch xs get S Q next
    b.1 = (indexedBranch xs get S Q old).1.1.1 ∧ b.2.1 ≤ (xs.length+2)^12 ∧
    b.2.2 = if 1 < Q.card then (next S (enumerate xs Q) (layerTree xs get Q)).2 else 0 := by
  obtain ⟨eq,_,_⟩ := tapeTree_spec all get Q
  unfold chargedBranch indexedBranch
  split
  · simp only [eq,h]
    exact ⟨rfl,treeCommands_le all get Q,trivial⟩
  · exact ⟨rfl,Nat.zero_le _,rfl⟩

#print axioms chargedBranch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
