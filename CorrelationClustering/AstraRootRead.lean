import CorrelationClustering.AstraRootBudget
import CorrelationClustering.AstraMixPrepare

namespace CorrelationClustering.Astra.Exec.Mix
open LP Bits
variable {V : Type*} [DecidableEq V] {n r : ℕ}

def rootRead (t : Prepared V) (k : ℕ) : Query V := fun c =>
  let a := t.paidNum k c
  let z := Bits.decode (a.1,t.den)
  (z.1,a.2+z.2)

theorem rootRead_spec (t : Prepared V) (ok : Ready n r t) (raw : RawBound t (laneBits n r)) :
    let read := rootRead t (laneBits n r)
    values read = t.rat ∧ Budget read r (allowance n r 0) := by
  constructor
  · funext c
    simp only [values,rootRead,(t.paidNum_spec ok raw c).1,Bits.decode_eq,Prepared.rat,
      unpackRat,Rat.divInt_eq_div,Int.cast_natCast]
  · intro c _
    obtain ⟨eq,a⟩ := t.paidNum_spec ok raw c
    let u := t.paidNum (laneBits n r) c
    let q : Fraction := (u.1,t.den)
    let b := mixBits n r
    have d : t.den < 2^(b+1) := ok.2.1.trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (bit_mix n r)))
    have num : u.1 ≤ t.den := eq.trans_le (ok.access c).1
    have w : scanWidth q ≤ b+1 := by
      simp only [scanWidth,q,Int.natAbs_natCast]
      exact max_le (Nat.size_le.mpr (num.trans_lt d)) (Nat.size_le.mpr d)
    have z := (normalized_spec q).2
    have fee : reduceFee (scanWidth q) ≤ reduceFee (b+1) := by
      unfold reduceFee passFee
      gcongr
    apply le_trans _ (raw_fee n r)
    refine Nat.add_le_add a ?_
    change (normalized q).2 + scanWidth q + scanWidth q + 1 ≤ b+1+1+reduceFee (b+1)+(b+1)+(b+1)+1
    omega

#print axioms rootRead_spec
end CorrelationClustering.Astra.Exec.Mix
