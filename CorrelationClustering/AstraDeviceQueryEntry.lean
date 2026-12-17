import CorrelationClustering.AstraDeviceQueryRoute

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem query_cap (n w j i k : ℕ) (hw : w ≤ n+1)
    (hj : j ≤ (n+1)*(4*w+4)+1) (hi : i ≤ 16*(n+2)^2+k) :
    queryCost n (n*(2*w+1)+1+w) w n j i ≤ 128*(n+2)^2+5*k := by
  unfold queryCost readCost
  nlinarith [Nat.mul_le_mul_left n hw,Nat.zero_le (n^2)]

#print axioms query_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev QueryPC := Sum (Sum (Sum (Sum (Sum TwinPC TwinPC) RoutePC) (Guard ReadPhase))
  (Sum Bool RoutePC)) (Guard (Sum MakePC BranchPC))

def queryInput (c : Fin n) (t : Tape) (P U : Finset (Fin n)) : Config QueryPC :=
  (.inl (.inl (.inl (.inl (.inl .start)))),packedMask P,t,wordBits (some c),packedMask U)

def queryOutput (label : Option (Fin n)) (t : Tape) (d : Config BranchPC) : Config QueryPC :=
  liftCfg Sum.inr (finished (protect (wordBits label).reverse [],t,[],[]) (liftCfg Sum.inr d))

def QueryTrace (U : Finset (Fin n)) (p : GridPass n) (c : Fin n) (k : ℕ) :=
  let t := rowInput id none p.1.val.rows []
  ∃ label d, Stops queryEntry (queryInput c t p.2 U) (queryOutput label t d) k ∧
    ∀ tab : RetainTable n, (label,childFromRun tab c d) = (retainEntry (List.finRange n) U p tab c).1

/-- The lookup and conditional scans are executed by one machine. The
child probe using the returned mask is still external. -/
theorem query_entry (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (fallback : p.1.val.fallback c = none) {k : ℕ} (h : EntryTrace U p c k) :
    ∃ i ≤ 128*(n+2)^2+5*k, QueryTrace U p c i := by
  let t := rowInput id none p.1.val.rows []
  let label := (wireLabel p.1.val id c).1
  have len : p.1.val.rows.length = n := p.1.property.trans List.length_finRange
  obtain ⟨j,hj,read⟩ := wire_execution p.1.val id c len.le []
  rw [fallback] at read
  obtain ⟨i,hi,d,scan,eq⟩ := plain_run p U c h
  have size : (wordBits label).reverse.length = (wordBits (some c)).length := by
    simp only [List.length_reverse,wordBits,field_length]
  have run := query_run (packedMask p.2) t (wordBits (some c)) (packedMask U)
    (wordBits label).reverse size read scan
  refine ⟨_,?_,label,d,run,eq⟩
  simp only [t,rowInput,List.length_append,wire_length,len,wireSize,List.length_nil,
    Nat.add_zero,wordBits,field_length,packedMask,List.length_map,List.length_finRange]
  exact query_cap n _ _ _ k (Nat.size_le.mpr Nat.lt_two_pow_self) hj hi

#print axioms query_entry
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem query_space (p : GridPass n) (U : Finset (Fin n)) (c : Fin n)
    (k : ℕ) (b : Config QueryPC)
    (h : drive queryEntry k (queryInput c (rowInput id none p.1.val.rows []) p.2 U) = some b) :
    tapeSize b ≤ 3*(n+2)^2 + 4*k := by
  apply (drive_space h).trans
  apply Nat.add_le_add_right
  have len : p.1.val.rows.length = n := p.1.property.trans List.length_finRange
  have hw : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [tapeSize,queryInput,rowInput,List.length_append,wire_length,len,wireSize,
    List.length_nil,Nat.add_zero,wordBits,field_length,packedMask,List.length_map,List.length_finRange]
  nlinarith [Nat.mul_le_mul_left n hw,Nat.zero_le (n^2)]

#print axioms query_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
