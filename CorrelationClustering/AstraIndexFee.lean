import CorrelationClustering.AstraClockScan
import CorrelationClustering.AstraRowCache

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face

/-- Two row lookups (flag and coefficient row), one column lookup and
three sign or tag tests. A vector lookup needs only the column part. -/
def loadFee (m l a b : ℕ) := 2*(m*a+1)+(l*b+1)+3

def scanFee (m l a b M : ℕ) :=
  (scanLoads l (2*m) + l) * loadFee m l a b + l*(M+2)

def askFee (m l a b M steps : ℕ) :=
  flagsFee m a + (2*m + steps * scanFee m l a b M + clockCap steps)

def gramLoads (m l : ℕ) := (l^2+l)*(2*m)

def endingFee (m l a b : ℕ) :=
  flagsFee m a + gramLoads m l * loadFee m l a b

def indexFee (m l a b M steps : ℕ) :=
  uniqueFee m a + uniqueFee l b + m*(askFee m l a b M steps+1) + endingFee m l a b

theorem key_fees {n r H : ℕ} (big : 4096 ≤ H) (hn : n ≤ H) (hr : r ≤ H) :
    rowFeeKey n r ≤ H^10 ∧ 5*r+6 ≤ H^10 := by
  have two : 2 ≤ H := by omega
  have c (x : ℕ) (h : x ≤ 4096) := Rate.small (h.trans big)
  have one : 1 ≤ H^0 := by simp
  have next := Rate.plus two (Rate.small hn) one
  have u := Rate.plus two (Rate.plus two next next) (c 3 (by decide))
  have v := Rate.plus two (Rate.times (c 5 (by decide)) (Rate.small hr)) (c 6 (by decide))
  have term := Rate.plus two (Rate.plus two u v) one
  have row := Rate.plus two (Rate.plus two (Rate.times
    (Rate.plus two (Rate.small hn) (c 3 (by decide))) term) one) u
  exact ⟨row.trans (Nat.pow_le_pow_right (by omega) (by decide)),
    v.trans (Nat.pow_le_pow_right (by omega) (by decide))⟩

theorem indexFee_power {m l a b M steps H : ℕ} (big : 4096 ≤ H) (hm : m ≤ H) (hl : l ≤ H)
    (ha : a ≤ H^10) (hb : b ≤ H^10) (hc : M ≤ H) (hs : steps ≤ H) :
    indexFee m l a b M steps ≤ H^36 := by
  have two : 2 ≤ H := by omega
  have one : 1 ≤ H^0 := by simp
  have d := Rate.small two
  have x := Rate.small hm
  have y := Rate.small hl
  have unique {n k : ℕ} (hn : n ≤ H^1) (hk : k ≤ H^10) :=
    Rate.times hn (Rate.plus two (Rate.plus two (Rate.times hn (Rate.plus two hk one)) one) one)
  have flags := Rate.times x (Rate.plus two (Rate.times x (Rate.plus two ha one)) one)
  have load := Rate.plus two (Rate.plus two
    (Rate.times d (Rate.plus two (Rate.times x ha) one)) (Rate.plus two (Rate.times y hb) one))
    (Rate.small (show 3 ≤ H by omega))
  have twice := Rate.times d x
  have reads := Rate.plus two (Rate.times twice (Rate.plus two (Rate.times d y) one)) y
  have scan := Rate.plus two (Rate.times (Rate.plus two reads y) load)
    (Rate.times y (Rate.plus two (Rate.small hc) d))
  have ask := Rate.plus two flags (Rate.plus two (Rate.plus two twice (Rate.times (Rate.small hs) scan))
    (clockCap_le (by omega : 4 ≤ H) hs))
  have gram := Rate.times (Rate.plus two (Rate.raise y 2) y) twice
  have endCost := Rate.plus two flags (Rate.times gram load)
  have total := Rate.plus two (Rate.plus two (Rate.plus two (unique x ha) (unique y hb))
    (Rate.times x (Rate.plus two ask one))) endCost
  exact total.trans (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms key_fees
#print axioms indexFee_power
end CorrelationClustering.Astra.Exec.Bits
