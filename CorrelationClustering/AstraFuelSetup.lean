import CorrelationClustering.AstraParameter

namespace CorrelationClustering.Astra.Exec.Bits
open LP Cut Code

/-- Compute both dimension factors with binary gates. The final addition
uses four spare positions so the literal 13 always fits. -/
def fuelSetup (w p : ℕ) :=
  let l := (lit 4 * (lit p + lit 1)).run
  let b := (lit 4096 * (lit p + lit 1)).run
  let a := adc (w.size+4) w 13 0
  ((l.1,b.1,a.1),l.2+b.2+(w.size+a.2+4))

theorem fuelSetup_eq (w p : ℕ) :
    (fuelSetup w p).1 = (limit p,Cut.block p,w+13) := by
  have x : w < 2^(w.size+4) := Nat.size_le.mp (by omega)
  have y : 13 < 2^(w.size+4) := (show 13 < 2^4 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [fuelSetup,(Code.run_spec _ le_rfl).1,eval_mul,eval_add,eval_lit,
    adc_spec _ _ _ 0 x y (by decide),add_zero,limit,Cut.block]

theorem fuelSetup_cost {w p H : ℕ} (big : 4096 ≤ H) (hw : w ≤ H^24) (hp : p ≤ H) :
    (fuelSetup w p).2 ≤ H^28 := by
  have two : 2 ≤ H := by omega
  have next := (leaf two hp).add (leaf two (by omega : 1 ≤ H))
  have a := ((leaf two (by omega : 4 ≤ H)).mul next).cost.2
  have b := ((leaf two big).mul next).cost.2
  have x : w < 2^(w.size+4) := Nat.size_le.mp (by omega)
  have y : 13 < 2^(w.size+4) := (show 13 < 2^4 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have le : w.size ≤ H^24 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hw
  have r := Rate.plus two (Rate.plus two le (Rate.plus two le (Rate.small (show 4 ≤ H by omega))))
    (Rate.small (show 4 ≤ H by omega))
  simp only [fuelSetup,adc_spec _ _ _ 0 x y (by decide)]
  exact (Rate.plus two (Rate.plus two a b) r).trans (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms fuelSetup_eq
#print axioms fuelSetup_cost
end CorrelationClustering.Astra.Exec.Bits
