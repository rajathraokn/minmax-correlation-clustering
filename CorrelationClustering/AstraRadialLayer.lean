import CorrelationClustering.AstraTickGrid

namespace CorrelationClustering.Astra.Exec
variable {V : Type*} [DecidableEq V] {xs : List V}

def radialLayer (xs : List V) (d : V → V → ℚ) (S : Finset V) (m u L k M : ℕ)
    (light : Finset V → Result V) (heavy : Heavy V) (fee : ℕ → ℕ → ℕ) : Result V :=
  let grid := Bits.Radial.compute xs d S m u L k M
  let prepared := grid.1
  let out := prepared.1.1
  let U := out.2
  let ps := prepared.1.2
  let tab := runJobs xs U ps light
  let H := U.filter (fun v => tab.1 v = blank ps)
  let pack := packCount (Bits.Radial.near d u) (enumerate xs H)
  let b := branch xs H pack.1 heavy
  let f := labelTable xs (splitKey tab.1 (blank ps) b.1.1)
  let joined := Bits.Radial.join xs d S U u out.1 f.1
  let work := tab.2.2 + pack.2 + b.2 + f.2 + joined.2
  (joined.1, fee (prepared.2+work) grid.2 + tab.2.1 + b.1.2)

theorem radialLayer_eq (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (d : V → V → ℚ)
    (S : Finset V) (K Z k M : ℕ) (hk : 0 < k) (light : Finset V → Result V)
    (heavy : Heavy V) (fee : ℕ → ℕ → ℕ) :
    let D : ℚ := 1/K
    let μ : ℚ := 1/((128*Z : ℕ) : ℚ)
    let t : ℚ := 1/(lightZ k Z)
    radialLayer xs d S (Bits.Radial.count K Z).1 (128*Z) (lightZ k Z) k M light heavy fee =
    layer xs d S D μ (μ/256) t k M light heavy
      (fun z => fee z (Bits.Ratio.compute xs d S D μ (μ/256) t k M).2) := by
  intro D μ t
  let H := 16+2*xs.length+k+⌊D/(32*μ)⌋₊
  have eq := (Bits.Ratio.compute_spec all nd d S D μ (μ/256) t k M
    (by unfold H; omega : 16 ≤ H) (by unfold H; omega) (by unfold H; omega) (by unfold H; omega)).1
  unfold D μ t at eq ⊢
  simp only [radialLayer,layer,Bits.Radial.compute_eq xs d S K Z k M hk,eq,
    Bits.Radial.near_eq,Bits.Radial.join_eq]

#print axioms radialLayer_eq
end CorrelationClustering.Astra.Exec
