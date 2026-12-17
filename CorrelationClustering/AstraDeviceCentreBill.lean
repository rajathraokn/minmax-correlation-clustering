import CorrelationClustering.AstraDeviceCentreParcel

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centreEnc (p : GridPass n) (t : Tape) :=
  protect (packedMask p.2) (protect (centreRow p) t)

def centreAux (_ : GridPass n) (v : Tape) := candidates (List.finRange n) v

def centreBill (p : GridPass n) :=
  6*n+3+1+30*(1+n+n*labelWidth n)+1+centreParcelCost p

theorem centre_bill (p : GridPass n) :
    centreBill p + 2 ≤ 100*(n+2)^3 := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have b := centre_bound p
  let r := n*(2*(n+1)+1)+1+(n+1)
  have row : (centreRow p).length ≤ r := by
    rw [centre_source]; unfold r; gcongr
  unfold centreBill centreParcelCost
  dsimp only
  apply le_trans (b := 6*n+3+1+30*(1+n+n*(n+1))+1+
    (3*(n*(n+1))+(6*r+6)*n+1+(2*r+1))+2)
  · gcongr
  · unfold r; ring_nf; omega

#print axioms centre_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem centre_time (ps : List (GridPass n)) :
    (ps.map centreBill).sum + 2*ps.length + 1 ≤ ps.length * (100*(n+2)^3) + 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul ps.length]
    have b := centre_bill p
    omega

#print axioms centre_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
