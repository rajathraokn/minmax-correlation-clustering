import CorrelationClustering.AstraFuelSetup

namespace CorrelationClustering.Astra.Exec.Bits
open LP Cut

/-- Precompute the small factors before the long product and log scans.
Reserve loop tests, shifts and index changes at the working width. -/
def fuelControl (w p : ℕ) := (p+w+2)*(8*(w+13))

def readyFuel (w p R : ℕ) :=
  let v := fuelSetup w p
  let t := boundProduct w R v.1.1 p
  let z := logTwo w t.1
  let a := adc v.1.2.2 z.1 1 0
  let b := mul v.1.2.2 a.1 v.1.2.2 v.1.2.1
  (b.1,t.2+z.2+a.2+b.2+v.2+fuelControl w p)

theorem readyFuel_eq (w p R : ℕ) :
    readyFuel w p R = ((fuelWord w p R).1,
      (fuelWord w p R).2 + (fuelSetup w p).2 + fuelControl w p) := by
  simp only [readyFuel,fuelSetup_eq,fuelWord]

theorem readyFuel_charge (w p R : ℕ) :
    (readyFuel w p R).2 = (fuelWord w p R).2 + (fuelSetup w p).2 + fuelControl w p :=
  congrArg Prod.snd (readyFuel_eq w p R)

theorem readyFuel_le {w p R H : ℕ} (big : 4096 ≤ H) (hw : w ≤ H^24) (hp : p ≤ H)
    (t : (fuelWord w p R).2 ≤ H^61) : (readyFuel w p R).2 ≤ H^63 := by
  have two : 2 ≤ H := by omega
  have v := fuelSetup_cost big hw hp
  have overhead : fuelControl w p ≤ H^52 :=
    Rate.times (Rate.plus two (Rate.plus two (Rate.small hp) hw) (Rate.small two))
      (Rate.times (Rate.small (show 8 ≤ H by omega)) (Rate.plus two hw (Rate.small (show 13 ≤ H by omega))))
  rw [readyFuel_charge]
  exact (Rate.plus two (Rate.plus two t v) overhead).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem readyFuel_cost {m p M H : ℕ} (big : 4096 ≤ H) (hm : m ≤ H) (hp : p ≤ H)
    (hc : M ≤ H) (pos : 1 ≤ M) :
    (readyFuel (fuelWidth m p M) p (radiusDen m p M)).2 ≤ H^63 := by
  have base := Cut.fuel_power big (Rate.small hm) (Rate.small hp) (Rate.small hc)
  change Cut.block p * fuelWidth m p M ≤ H^(6*1+18) at base
  have n := (Nat.le_mul_of_pos_left _ (show 0 < Cut.block p by unfold Cut.block; positivity)).trans base
  have cost := (fuelWord_spec m p M pos).2.trans
    (fuelFee_power big (Rate.small hm) (Rate.small hp) (Rate.small hc))
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at n cost
  exact readyFuel_le big n hp cost

#print axioms readyFuel_eq
#print axioms readyFuel_cost
end CorrelationClustering.Astra.Exec.Bits
