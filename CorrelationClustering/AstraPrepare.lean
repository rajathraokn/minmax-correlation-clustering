import CorrelationClustering.AstraReadyFuel

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face

theorem Code.run_val (x : Code) : x.run.1 = x.val :=
  (x.run_spec le_rfl).1

structure Settings where
  precision : ℚ
  step : ℚ
  rounds : ℕ

def prepare (m p M : ℕ) : Settings × ℕ :=
  let d := (precisionCode m p M).run
  let r := (radiusCode m p M).run
  let s := (stepCode p).run
  let w := (fuelWidthCode m p M).run
  let t := readyFuel w.1 p r.1
  (⟨unitRat d.1,unitRat s.1,t.1⟩,d.2+r.2+s.2+w.2+t.2)

def settings (m p M : ℕ) : Settings :=
  ⟨weakPrecision m p M,Cut.step p,Cut.fuel p (Cut.radiusDen m p M)⟩

theorem prepare_eq (m p M : ℕ) (pos : 1 ≤ M) :
    (prepare m p M).1 = settings m p M := by
  simp only [prepare,Code.run_val,precisionCode_eq m p M pos,stepCode_eq,
    radiusCode_eq m p M pos,fuelWidthCode_eq,readyFuel_eq,(fuelWord_spec m p M pos).1,settings]

theorem prepare_cost {m p M H : ℕ} (big : 4096 ≤ H) (hm : m ≤ H) (hp : p ≤ H)
    (hc : M ≤ H) (pos : 1 ≤ M) : (prepare m p M).2 ≤ H^82 := by
  have two : 2 ≤ H := by omega
  obtain ⟨a,b,c,d⟩ := parameter_fits (by omega : 128 ≤ H) hm hp hc
  have t := readyFuel_cost big hm hp hc pos
  simp only [prepare,Code.run_val,radiusCode_eq m p M pos,fuelWidthCode_eq]
  exact (Rate.plus two (Rate.plus two (Rate.plus two (Rate.plus two
    a.cost.2 b.cost.2) c.cost.2) d.cost.2) t).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

#print axioms prepare_eq
#print axioms prepare_cost
end CorrelationClustering.Astra.Exec.Bits
