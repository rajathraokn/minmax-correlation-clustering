import CorrelationClustering.AstraZBranchWalk

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def zCap (n m : ℕ) :=
  let c := m^2 * (2*vertexFee n)
  m*(m*(3+m*(2+c+c))+1)

def zTable (xs : List (Fin n)) (read : Query (Fin n)) : LabelSource n (Fin n) × ℕ :=
  let get := (meterMatrix xs read).1
  let rows := xs.map fun b => (b,zFirst xs get b xs)
  (⟨rows.map (fun p => (p.1,p.2.1)),id⟩,(rows.map (fun p => p.2.2)).sum)

theorem zTable_spec (xs : List (Fin n)) (read : Query (Fin n)) :
    (zTable xs read).1 = (sourceZero xs read).1 ∧ (zTable xs read).2 ≤ zCap n xs.length := by
  obtain ⟨eq,b⟩ := meterMatrix_spec xs read
  have t := fun i => zFirst_spec xs (meterMatrix xs read).1 i xs _ b
  simp only [zTable,sourceZero,sourceTab,List.map_map,Function.comp_def]
  constructor
  · rw [← eq]
    simp only [fun i => (t i).1]
  · exact Words.sum_le_length _ _ _ (fun i _ => (t i).2)

#print axioms zTable_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem zCap_seed (n r : ℕ) : zCap n n ≤ (seedFee n r)^2 := by
  have s : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have cap : n ≤ cellCap n r := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (n^2+1)^r))
  unfold zCap vertexFee seedFee
  dsimp only
  calc
    _ ≤ n*(n*(3+n*(2+n^2*(2*(n+n+3))+n^2*(2*(n+n+3))))+1) := by gcongr
    _ ≤ ((n+1)*(16*(n+11)^3))^2 := by ring_nf; omega
    _ ≤ _ := by gcongr

#print axioms zCap_seed
end CorrelationClustering.Astra.Exec.Bits.Radial
