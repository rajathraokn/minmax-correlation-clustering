import CorrelationClustering.AstraWordTree

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def wordLookup (ps : List (Finset (Fin n))) (f : Finset (Fin n) → Result (Fin n))
    (key : Finset (Fin n)) :=
  let z := lookupCount (id,0) key (ps.map (fun p => (p,f p)))
  (z.1.1,z.2)

theorem wordLookup_eq (ps : List (Finset (Fin n))) {f g : Finset (Fin n) → Result (Fin n)}
    (h : ∀ p, (f p).1 = (g p).1) : wordLookup ps f = wordLookup ps g := by
  funext key
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [wordLookup,List.map_cons,lookupCount] at ih ⊢
    split
    · exact Prod.ext (h p) rfl
    · have t := congrArg (fun z : Result (Fin n) => (z.1,1+z.2)) ih
      exact t

#print axioms wordLookup_eq
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def wordCache (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (f : Finset (Fin n) → Result (Fin n)) :=
  let raw := meterJobs xs U ps (fun p => tapeLabel p.1)
  let keys := (distinctCount raw.1).1
  let tab := keys.map (fun p => (p,f p))
  let look := fun P =>
    let z := lookupCount (id,0) P tab
    (z.1.1,z.2)
  ((codeTable xs U ps look).1,raw.2,(tab.map (fun t => t.2.2)).sum)

theorem wordCache_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    {f g : Finset (Fin n) → Result (Fin n)} (h : ∀ p, (f p).1 = (g p).1) :
    let grid := (indexedGrid xs get S m u L k M).1.1.1
    let a := wordCache xs grid.1.2 grid.2 f
    a.1 = (runJobs xs grid.1.2 grid.2 g).1 ∧ a.2.1 ≤ jobCap xs.length ∧
    a.2.2 = ((layerSets xs get S m u L k M).map (fun p => (f p).2)).sum := by
  intro grid a
  obtain ⟨eq,b⟩ := tapeJobs_spec all nd get S m u L k M
  refine ⟨?_,b,?_⟩
  · change (codeTable xs grid.1.2 grid.2 (wordLookup
      (distinctCount (tapeJobs xs get S m u L k M).1).1 f)).1 = _
    rw [eq,wordLookup_eq _ h]
    rfl
  · dsimp only [tapeJobs] at eq
    simp only [a,wordCache,grid,eq,layerSets,List.map_map,Function.comp_def]

#print axioms wordCache_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def wordBranch (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S Q : Finset (Fin n)) (next : Resume (Fin n)) :=
  if 1 < Q.card then
    let t := tapeTree xs get Q
    let z := next S (enumerate xs Q) t.1
    (z.1,t.2,z.2)
  else (rep xs (fun _ => ()),0,0)

theorem wordBranch_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (get : Fin n → Fin n → ℚ × ℕ) (S Q : Finset (Fin n)) {next old : Resume (Fin n)}
    (h : ∀ A qs tree, (next A qs tree).1 = (old A qs tree).1) :
    let b := wordBranch xs get S Q next
    b.1 = (indexedBranch xs get S Q old).1.1.1 ∧ b.2.1 ≤ treeCapBits xs.length ∧
    b.2.2 = if 1 < Q.card then (next S (enumerate xs Q) (layerTree xs get Q)).2 else 0 := by
  obtain ⟨eq,_,bound⟩ := tapeTree_spec all get Q
  unfold wordBranch indexedBranch
  split
  · simp only [eq,h]
    exact ⟨rfl,bound,trivial⟩
  · exact ⟨rfl,Nat.zero_le _,rfl⟩

#print axioms wordBranch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- The output is the clustering and the charge of the two word programs.
The existing indexed counter is retained as the comparison bound. -/
def wordLayer (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (f : Finset (Fin n) → Result (Fin n))
    (next : Resume (Fin n)) : Result (Fin n) :=
  let grid := (indexedGrid xs get S m u L k M).1.1.1
  let tab := wordCache xs grid.1.2 grid.2 f
  let H := grid.1.2.filter (fun v => tab.1 v = blank grid.2)
  let Q := (indexedPack xs get u (enumerate xs H)).1.1
  let b := wordBranch xs get H Q next
  let lab := labelTable xs (splitKey tab.1 (blank grid.2) b.1)
  ((indexedJoin xs get S grid.1.2 u grid.1.1 lab.1).1.1,tab.2.1+b.2.1+tab.2.2+b.2.2)

def wordBound (m : ℕ) (a b : Result (Fin n)) := a.1 = b.1 ∧ a.2 ≤ tablesCap m * b.2

theorem wordLayer_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    {f g : Finset (Fin n) → Result (Fin n)} {next old : Resume (Fin n)}
    (fee : ℕ → ℕ → ℕ) (pos : ∀ i j, 1 ≤ fee i j)
    (hc : ∀ P, wordBound xs.length (f P) (g P))
    (hn : ∀ A qs tree, wordBound xs.length (next A qs tree) (old A qs tree)) :
    wordBound xs.length (wordLayer xs get S m u L k M f next)
      (indexedLayer xs get S m u L k M g old fee).1 := by
  obtain ⟨eq,c,sum⟩ := wordCache_spec all nd get S m u L k M (fun P => (hc P).1)
  let h := layerHeavy xs get S m u L k M g
  obtain ⟨br,b,extra⟩ := wordBranch_spec all get h.1 h.2 (fun A qs tree => (hn A qs tree).1)
  dsimp only [h,layerHeavy] at br b extra
  simp only [wordBound,wordLayer,eq,br,sum,extra]
  refine ⟨rfl,?_⟩
  apply layer_scale
  · intro i j
    exact (Nat.add_le_add c b).trans (Nat.le_mul_of_pos_right _ (pos i j))
  · exact fun P => (hc P).2
  · exact (hn _ _ _).2

#print axioms wordLayer_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
