import CorrelationClustering.AstraDeviceRelayRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def censusPairs (ps : List (GridPass n)) :=
  ps.map fun p => (packedMask p.2,centreRow p)

theorem census_feed (ps : List (GridPass n)) (a : Tape) :
    censusRows (censusPairs ps) a = seriesFeed centreEnc ps a := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold censusPairs at ih ⊢
    rw [List.map_cons,censusRows,ih]
    rfl

#print axioms census_feed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def censusTime (ps : List (GridPass n)) :=
  2*csCost (censusPairs ps)+6*n+ps.length+6

theorem census_pass (ps : List (GridPass n)) (U : Finset (Fin n)) (t x v : Tape) :
    Stops census (.ini,[],seriesFeed centreEnc ps (protect (packedMask U).reverse (false::t)),x,v)
      (.fin,counterInput ps U t x v) (censusTime ps) := by
  have h := census_correct (censusPairs ps) (packedMask U).reverse (false::t) x v
  rw [census_feed,List.length_reverse,show (packedMask U).length = n by simp [packedMask],
      show (censusPairs ps).length = ps.length by simp [censusPairs]] at h
  exact h

#print axioms census_pass
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem census_bill (ps : List (GridPass n)) :
    2*csCost (censusPairs ps)+ps.length ≤ ps.length * (32*(n+2)^2) := by
  induction ps with
  | nil => simp [csCost,censusPairs]
  | cons p ps ih =>
    have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have e : 2*(3*n+3*(centreRow p).length+3)+1 ≤ 32*(n+2)^2 := by
      rw [centre_source]; nlinarith [Nat.mul_le_mul_left n w]
    unfold censusPairs at ih ⊢
    rw [List.map_cons,csCost,List.length_cons,Nat.succ_mul ps.length,
      show (packedMask p.2).length = n by simp [packedMask]]
    omega

#print axioms census_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
