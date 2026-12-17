import CorrelationClustering.AstraScanCuts

namespace CorrelationClustering.Astra.Exec.Bits

def emptyFuel (w t : ℕ) := compareLE w t 0 0
def tick (w t i : ℕ) := (subBits w t 1 0,(adc w i 1 0).1)

theorem emptyFuel_spec {w t : ℕ} (ht : t < 2^w) :
    emptyFuel w t = decide (t = 0) := by
  simp [emptyFuel,compare_spec _ _ 0 0 ht (by positivity) (by decide)]

theorem tick_spec {w t i : ℕ} (fit : i+(t+1) < 2^w) :
    tick w (t+1) i = (t,i+1) := by
  simp only [tick,subBits_spec _ _ 1 0 (by omega : t+1 < 2^w) (by decide) (by omega),
    adc_spec w i 1 0 (by omega) (by omega) (by decide),add_zero,Nat.add_sub_cancel]

/-- At each entry reserve the zero test, a subtraction, an addition,
and tests for the answer and zero normal. Include the exhaustion entry. -/
def tickFee (w : ℕ) := 3*w+4
def clockCap (t : ℕ) := t.size + (t+1)*tickFee t.size

theorem clockCap_le {t H : ℕ} (big : 4 ≤ H) (ht : t ≤ H) : clockCap t ≤ H^7 := by
  have two : 2 ≤ H := by omega
  have one : 1 ≤ H^0 := by simp
  have a := Rate.small ((Nat.size_le.mpr Nat.lt_two_pow_self).trans ht)
  have f := Rate.plus two (Rate.times (Rate.small (show 3 ≤ H by omega)) a) (Rate.small big)
  have cap := Rate.plus two a (Rate.times (Rate.plus two (Rate.small ht) one) f)
  exact cap.trans (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms tick_spec
#print axioms clockCap_le
end CorrelationClustering.Astra.Exec.Bits
