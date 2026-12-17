import CorrelationClustering.AstraPackedTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def packedMaskFee (n : ℕ) := n*(2+n*vertexFee n)

def packedSetup (n m : ℕ) := 3*(m*packedSpan n+1) +
  m*(packedMaskFee n+3*n+1)+packedMaskFee n

theorem packedCap (n : ℕ) :
    packedSetup n n + (n*packedStep n+1) ≤ (n+2)^8 := by
  have s : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have b : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  let bill (w v : ℕ) :=
    let width := 2*n*(2*w+1)+1
    let mask := n*(2+n*v)
    3*(n*(1+n+width)+1)+(n*(mask+3*n+1))+mask+
      (n*(1+3*n+width+2*n*(1+2*w+v)+1)+1)
  change bill (labelWidth n) (vertexFee n) ≤ _
  apply le_trans (b := bill (n+1) (n+n+3))
  · unfold bill vertexFee
    dsimp only
    gcongr
  · unfold bill
    dsimp only
    ring_nf
    omega

#print axioms packedCap
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Rebuild the packed table for a request. Reserve a write, copy and rewind
per tape cell, two mask passes plus vertex comparisons, and row list visits.
Evaluating the producer's fallback function is outside this charge. -/
def packedChild (tab : RetainTable n) (P : Finset (Fin n)) (x : Fin n) :=
  let z := packedProbe x (packedMask P) n (packedTable tab)
  (z.1,packedSetup n tab.length+z.2)

theorem packedChild_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (tab : RetainTable n) (P : Finset (Fin n)) (x : Fin n) (len : tab.length ≤ n) :
    (packedChild tab P x).1 = (childView (projectChildren tab) P).1 x ∧
    (packedChild tab P x).2 ≤ (n+2)^8 := by
  obtain ⟨eq,b⟩ := packedProbe_spec all P x tab n len
  constructor
  · have e : (maskChild xs (projectChildren tab) P x).1 =
        (childView (projectChildren tab) P).1 x := (maskChild_spec all (projectChildren tab) P x).1
    rw [← e]
    simp only [packedChild,eq,maskChild,projectChildren,retainMask]
    cases (maskScan xs P tab).1 <;>
      simp only [Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
        retainView,fun f => (tapeLabel_spec f x).1]
  · apply (Nat.add_le_add (le_refl (packedSetup n tab.length)) b).trans
    apply le_trans _ (packedCap n)
    unfold packedSetup
    gcongr

#print axioms packedChild_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
