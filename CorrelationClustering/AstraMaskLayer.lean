import CorrelationClustering.AstraMaskCache

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskLayerCap (m : ℕ) := jobCap m + m^2*maskCap m + m*entryCap m + treeCapBits m

theorem maskLayerCap_le (m : ℕ) : maskLayerCap m ≤ (m+2)^14 := by
  unfold maskLayerCap jobCap entryCap scanCap maskCap treeCapBits treeFuel History.fee
  dsimp only
  ring_nf
  omega

#print axioms maskLayerCap_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskLayer (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (f : Finset (Fin n) → Result (Fin n))
    (next : Resume (Fin n)) : Result (Fin n) :=
  let grid := (indexedGrid xs get S m u L k M).1.1.1
  let tab := maskCache xs grid.1.2 grid.2 f
  let H := grid.1.2.filter (fun v => tab.1 v = blank grid.2)
  let Q := (indexedPack xs get u (enumerate xs H)).1.1
  let b := wordBranch xs get H Q next
  let lab := labelTable xs (splitKey tab.1 (blank grid.2) b.1)
  ((indexedJoin xs get S grid.1.2 u grid.1.1 lab.1).1.1,tab.2.1+b.2.1+tab.2.2+b.2.2)

def maskBound (m : ℕ) (a b : Result (Fin n)) := a.1 = b.1 ∧ a.2 ≤ maskLayerCap m * b.2

theorem maskLayer_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    {f g : Finset (Fin n) → Result (Fin n)} {next old : Resume (Fin n)}
    (fee : ℕ → ℕ → ℕ) (pos : ∀ i j, 1+k ≤ fee i j)
    (hc : ∀ P, maskBound xs.length (f P) (g P))
    (hn : ∀ A qs tree, maskBound xs.length (next A qs tree) (old A qs tree)) :
    maskBound xs.length (maskLayer xs get S m u L k M f next)
      (indexedLayer xs get S m u L k M g old fee).1 := by
  obtain ⟨eq,c,sum⟩ := maskCache_spec all nd get S m u L k M (fun P => (hc P).1)
  let h := layerHeavy xs get S m u L k M g
  obtain ⟨br,b,extra⟩ := wordBranch_spec all get h.1 h.2 (fun A qs tree => (hn A qs tree).1)
  dsimp only [h,layerHeavy] at br b extra
  simp only [maskBound,maskLayer,eq,br,sum,extra]
  refine ⟨rfl,?_⟩
  apply layer_scale
  · intro i j
    apply (Nat.add_le_add c b).trans
    apply le_trans _ (Nat.mul_le_mul_left _ (pos i j))
    unfold maskLayerCap
    ring_nf
    omega
  · exact fun P => (hc P).2
  · exact (hn _ _ _).2

#print axioms maskLayer_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
