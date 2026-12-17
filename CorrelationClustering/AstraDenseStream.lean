import CorrelationClustering.AstraSolveReads

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {ι κ : Type*}

/-- Reuse the two word fields for a signed coefficient and its construction
charge. Both are read back from the same stream before any LP query. -/
def storeRows (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ)
    (ids : List ι) (ks : List κ) (f : ι → κ → ℤ × ℕ) :=
  let raw := ids.map fun i => (i,ks.map fun j => (j,f i j))
  let s := putBlock putFraction raw []
  let data := (takeBlock takeFraction ids ks s).1
  let t := data.map fun p =>
    let cells := p.2
    let read := fun j => let z := paidRead key j ((0 : ℤ),0) cells
                         (z.1.1,z.2)
    (p.1,(read,(cells.map fun z => z.2.2).sum))
  let get := fun i j =>
    let r := paidRead row i ((fun _ : κ => ((0 : ℤ),0)),0) t
    let c := r.1.1 j
    (c.1,r.2+c.2)
  ((get,(t.map fun z => z.2.2).sum),3*s.length+5*(ids.length*ks.length+ids.length))

theorem storeRows_eq (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ)
    (ids : List ι) (ks : List κ) (f : ι → κ → ℤ × ℕ) :
    (storeRows row key ids ks f).1 = cacheRows row key ids ks f := by
  have eq := block_spec ids ks f takeFraction_spec []
  simp only [storeRows,eq,cacheRows,saved,List.map_map,Function.comp_def]

def denseStreamCap (m l n r : ℕ) :=
  3*(m*l*(2*height n+2*((n+3)*termCharge r (height n))+3)) + 5*(m*l+m)

theorem pair_length (x : ℤ × ℕ) (s : StreamBits) :
    (putFraction x s).length ≤ 2*x.1.natAbs+2*x.2+3+s.length := by
  have small (y : ℕ) : y.size ≤ y := Nat.size_le.mpr Nat.lt_two_pow_self
  have a := small x.1.natAbs
  have b := small x.2
  simp only [putFraction,putInt,putNat,List.length_cons,putDigits_length]
  omega

theorem storeRows_cost (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ)
    (ids : List ι) (ks : List κ) (f : ι → κ → ℤ × ℕ) (n r : ℕ)
    (val : ∀ i j, (f i j).1.natAbs ≤ height n)
    (fee : ∀ i j, (f i j).2 ≤ (n+3)*termCharge r (height n)) :
    (storeRows row key ids ks f).2 ≤ denseStreamCap ids.length ks.length n r := by
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply block_length
  intro i j s
  exact (pair_length (f i j) s).trans (by have := val i j; have := fee i j; omega)

#print axioms storeRows_eq
#print axioms storeRows_cost
end CorrelationClustering.Astra.Exec.Bits
