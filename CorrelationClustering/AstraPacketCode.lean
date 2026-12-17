import CorrelationClustering.AstraClipBits

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face Code

def packetCode (n r : ℕ) :=
  let v := lit n
  let h := power (power v 2 + lit 1) r
  let p := h * power v 4
  let m := v*(v+lit 2) + h*(power v 4*(v+lit 8))
  p*(p+m+lit 2*((v+lit 3)*(v+lit 1)))

def laneCode (n r : ℕ) := (lit n+lit 4)*(lit n+lit 1) + packetCode n r

theorem packetCode_eq (n r : ℕ) : (packetCode n r).run.1 = bitBound n r := by
  simp [run_val,packetCode,bitBound]

theorem laneCode_eq (n r : ℕ) : (laneCode n r).run.1 = laneBits n r := by
  simp [run_val,laneCode,packetCode,laneBits,bitBound]

theorem packetCode_cost {n r H : ℕ} (big : 4096 ≤ H) (hn : n ≤ H) (hr : r ≤ H) :
    (packetCode n r).run.2 ≤ H^90 ∧ (laneCode n r).run.2 ≤ H^90 := by
  have two : 2 ≤ H := by omega
  have c (x : ℕ) (h : x ≤ 4096) := leaf two (h.trans big)
  have a := c 1 (by decide)
  have b := c 2 (by decide)
  have v := leaf two hn
  have h := ((v.pow two).add a).pow hr
  have t := v.pow (show 4 ≤ H by omega)
  have p := h.mul t
  have m := (v.mul (v.add b)).add (h.mul (t.mul (v.add (c 8 (by decide)))))
  have code : Code.Fits H (packetCode n r) 24 :=
    (p.mul ((p.add m).add (b.mul ((v.add (c 3 (by decide))).mul (v.add a))))).widen (by decide)
  have lane : Code.Fits H (laneCode n r) 26 :=
    ((v.add (c 4 (by decide))).mul (v.add a)).add code
  exact ⟨code.cost.2.trans (Nat.pow_le_pow_right (by omega) (by decide)),
    lane.cost.2.trans (Nat.pow_le_pow_right (by omega) (by decide))⟩

/-- Each column reads a stored Cramer numerator. Reserve one full key scan
for that read, then one clipping pass per numerator and denominator. -/
def packFee (l k b : ℕ) :=
  l*(l*k+1) + (l+1)*(3*b+1) + (l+1)

theorem packFee_power {l k b H : ℕ} (big : 4096 ≤ H) (hl : l ≤ H) (hk : k ≤ H^10) (hb : b ≤ H) :
    packFee l k b ≤ H^17 := by
  have two : 2 ≤ H := by omega
  have one : 1 ≤ H^0 := by simp
  have x := Rate.small hl
  have u := Rate.times x (Rate.plus two (Rate.times x hk) one)
  have v := Rate.plus two x one
  have w := Rate.plus two (Rate.times (Rate.small (show 3 ≤ H by omega)) (Rate.small hb)) one
  exact (Rate.plus two (Rate.plus two u (Rate.times v w)) v).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms packetCode_eq
#print axioms laneCode_eq
#print axioms packetCode_cost
#print axioms packFee_power
end CorrelationClustering.Astra.Exec.Bits
