import CorrelationClustering.AstraRetainCache
import CorrelationClustering.AstraRetainSplit
import CorrelationClustering.AstraRetainAttach

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Each child result is kept with its key. The only callbacks are distinct
light children and the conditional heavy continuation. -/
def retainLayer {xs : List (Fin n)} (nd : xs.Nodup) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (f : Finset (Fin n) → Retained n)
    (next : RetainResume n) : Retained n :=
  let grid := (sourceGrid xs get S m u L k M).1.1.1
  let tab := retainCache nd grid.1.2 grid.2 f
  let r := blank (grid.2.map viewPass)
  let a := heavyScan xs grid.1.2 tab.1 r
  let Q := (indexedPack xs get u (enumerate xs a.1)).1.1
  let b := retainBranch xs get a.1 Q next
  let lab := retainSplit nd tab.1 r b.1
  let p : Fitted n (Option (Fin n)) := ⟨grid.1.1.val,grid.1.1.property.le.trans (retainSize nd)⟩
  let z := retainFinal nd get S grid.1.2 u p lab.1
  (z.1,tab.2.1+b.2.1+a.2+lab.2+z.2+tab.2.2+b.2.2)

theorem retainLayer_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    {f : Finset (Fin n) → Retained n} {g : Finset (Fin n) → Result (Fin n)}
    {next : RetainResume n} {old : Resume (Fin n)}
    (fee : ℕ → ℕ → ℕ) (pos : ∀ i j, 1+k ≤ fee i j)
    (hc : ∀ P, flagBound xs.length (retainView (f P)) (g P))
    (hn : ∀ A qs tree, flagBound xs.length (retainView (next A qs tree)) (old A qs tree)) :
    flagBound xs.length (retainView (retainLayer nd get S m u L k M f next))
      (indexedLayer xs get S m u L k M g old fee).1 := by
  let grid := (sourceGrid xs get S m u L k M).1.1.1
  let tab := retainCache nd grid.1.2 grid.2 f
  let r := blank (grid.2.map viewPass)
  let p : Fitted n (Option (Fin n)) := ⟨grid.1.1.val,grid.1.1.property.le.trans (retainSize nd)⟩
  obtain ⟨eq,c,sum⟩ := retainCache_spec all nd get S m u L k M (f := f) (g := g)
    (fun P => (hc P).1)
  obtain ⟨he,d⟩ := heavyScan_spec all grid.1.2 tab.1 r
  let h := layerHeavy xs get S m u L k M g
  obtain ⟨br,b,extra⟩ := retainBranch_spec all get h.1 h.2 (next := next) (old := old)
    (fun A qs tree => (hn A qs tree).1)
  let out := (retainBranch xs get h.1 h.2 next).1
  obtain ⟨lab,e⟩ := retainSplit_spec all nd tab.1 r out (retainCache_length nd grid.1.2 grid.2 f)
  obtain ⟨fin,z⟩ := retainFinal_spec all nd get S grid.1.2 u p (retainSplit nd tab.1 r out).1
  have len : r.length = k := by
    simp only [r,blank,List.length_map]
    exact (retainJobs_spec all nd get S m u L k M).2.2.2
  rw [len] at d e
  have hn' : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have cap := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c b) d) e) z).trans
    (flagWork_le hn' k)
  have eg := sourceGrid_spec xs get S m u L k M
  have ho : (heavyScan xs grid.1.2 tab.1 r).1 = h.1 := by
    rw [he]
    simp only [tab,r,grid,h,layerHeavy,← eg,viewWork,viewPass,eq]
  dsimp only [tab,r,grid,p,out] at ho lab fin cap
  have hq : (indexedPack xs get u (enumerate xs h.1)).1.1 = h.2 := rfl
  simp only [flagBound,retainView,retainLayer,ho,hq,sum]
  constructor
  · rw [fin,lab,br,eq]
    simp only [indexedLayer,h,layerHeavy,← eg,viewWork,viewPass]
  · rw [extra]
    apply layer_scale
    · exact fun i j => cap.trans (Nat.mul_le_mul_left _ (pos i j))
    · exact fun P => (hc P).2
    · exact (hn _ _ _).2

#print axioms retainLayer_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
