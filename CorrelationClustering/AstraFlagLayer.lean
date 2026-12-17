import CorrelationClustering.AstraFlagFinal

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def flagWork (m n v k : ℕ) :=
  let e := 1+k*(2*v)
  let c := e+(n+2)^8
  jobCap m + m^2*maskCap m + k*codesFee m + (m+2)^12 + m*e +
    (m*c + m*(c + m*(e+v))) + finalFee m n v

def flagLayerCap (m : ℕ) := flagWork m m (m+m+3) 1

theorem flagLayerCap_le (m : ℕ) : flagLayerCap m ≤ (m+2)^14 := by
  unfold flagLayerCap flagWork jobCap codesFee marksFee flagFee pairFee entryCap scanCap maskCap
    finalFee attachFee
  dsimp only
  ring_nf
  omega

#print axioms flagLayerCap_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem flagWork_le {m n : ℕ} (h : n ≤ m) (k : ℕ) :
    jobCap m + m^2*maskCap m + k*codesFee m + (m+2)^12 +
      m*codeFee n k + splitFee m n k + finalFee m n (vertexFee n) ≤ flagLayerCap m * (1+k) := by
  have s : n.size ≤ m := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h
  have v : vertexFee n ≤ m+m+3 := by unfold vertexFee; omega
  calc
    _ ≤ flagWork m m (m+m+3) k := by
      unfold splitFee flagWork codeFee finalFee attachFee
      dsimp only
      gcongr
    _ ≤ _ := by
      unfold flagLayerCap flagWork
      dsimp only
      ring_nf
      omega

#print axioms flagWork_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def flagLayer (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (f : Finset (Fin n) → Result (Fin n))
    (next : Resume (Fin n)) : Result (Fin n) :=
  let grid := (indexedGrid xs get S m u L k M).1.1.1
  let tab := flagCache xs grid.1.2 grid.2 f
  let a := heavyScan xs grid.1.2 tab.1 (blank grid.2)
  let H := a.1
  let Q := (indexedPack xs get u (enumerate xs H)).1.1
  let b := chargedBranch xs get H Q next
  let lab := splitTable xs tab.1 (blank grid.2) b.1
  let z := flagFinal xs get S grid.1.2 u grid.1.1 lab.1
  (z.1,tab.2.1+b.2.1+a.2+lab.2+z.2+tab.2.2+b.2.2)

def flagBound (m : ℕ) (a b : Result (Fin n)) := a.1 = b.1 ∧ a.2 ≤ flagLayerCap m * b.2

theorem flagLayer_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    {f g : Finset (Fin n) → Result (Fin n)} {next old : Resume (Fin n)}
    (fee : ℕ → ℕ → ℕ) (pos : ∀ i j, 1+k ≤ fee i j)
    (hc : ∀ P, flagBound xs.length (f P) (g P))
    (hn : ∀ A qs tree, flagBound xs.length (next A qs tree) (old A qs tree)) :
    flagBound xs.length (flagLayer xs get S m u L k M f next)
      (indexedLayer xs get S m u L k M g old fee).1 := by
  let grid := (indexedGrid xs get S m u L k M).1.1.1
  let tab := flagCache xs grid.1.2 grid.2 f
  let r := blank grid.2
  obtain ⟨eq,c,sum⟩ := flagCache_spec all nd get S m u L k M (fun P => (hc P).1)
  obtain ⟨he,d⟩ := heavyScan_spec all grid.1.2 tab.1 r
  let h := layerHeavy xs get S m u L k M g
  obtain ⟨br,b,extra⟩ := chargedBranch_spec all get h.1 h.2 (fun A qs tree => (hn A qs tree).1)
  let out := (chargedBranch xs get h.1 h.2 next).1
  obtain ⟨lab,e⟩ := splitTable_spec all tab.1 r out (flagCache_length xs grid.1.2 grid.2 f)
  obtain ⟨fin,z⟩ := flagFinal_spec all get S grid.1.2 u grid.1.1 (splitTable xs tab.1 r out).1
  have len : r.length = k := by
    rw [show r.length = grid.2.length from List.length_map _]
    exact (maskLength all nd get S m u L k M).2
  rw [len] at d e
  have hn' : n ≤ xs.length := by simpa using Ratio.size_bound all (Finset.univ : Finset (Fin n))
  have cap := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c b) d) e) z).trans
    (flagWork_le hn' k)
  dsimp only [tab,r,grid] at he
  dsimp only [tab,r,grid,out,h,layerHeavy] at br b extra lab fin cap
  rw [eq] at he
  simp only [flagBound,flagLayer,he,eq,sum]
  constructor
  · rw [eq] at lab fin
    rw [fin,lab,br]
    rfl
  · rw [eq] at cap
    rw [extra]
    apply layer_scale
    · exact fun i j => cap.trans (Nat.mul_le_mul_left _ (pos i j))
    · exact fun P => (hc P).2
    · exact (hn _ _ _).2

#print axioms flagLayer_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def flagMeter (n : ℕ) : LayerMeter n :=
  ⟨flagLayerCap,flagLayerCap_le,flagLayer,flagLayer_spec⟩

/-- Recursive label, mark, split and tree charges including word controllers.
Other control events, storage, allocation and transfers still require bounds. -/
theorem flag_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := meterDriver (flagMeter n) G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((combinedAudit G r + runPayload G r + a.2 : ℕ) : ℝ) ≤
      3 * ((n : ℝ)^(1600720/δ))^2) := by
  exact meter_rate (flagMeter n) G ε he q

#print axioms flag_rate
end CorrelationClustering.Astra.Exec.Bits.Radial
