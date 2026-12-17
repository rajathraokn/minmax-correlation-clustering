import CorrelationClustering.AstraDeviceRunBranch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def flagTable {C : Type} [Fintype C] (p : Bool → Table C) : Table (Bool × C)
  | (r,q),t => (p r q t).map fun z => ((r,z.1),z.2)

theorem flag_step {C : Type} [Fintype C] (p : Bool → Table C) (r : Bool) (x : Config C) :
    step (flagTable p) (liftCfg (Prod.mk r) x) =
      (step (p r) x).map (liftCfg (Prod.mk r)) := by
  obtain ⟨q,t⟩ := x
  simp only [table_step,liftCfg,flagTable]
  cases p r q (top4 t) <;> rfl

theorem flag_stops {C : Type} [Fintype C] (p : Bool → Table C) (r : Bool)
    {x y : Config C} {k : ℕ} (h : Stops (p r) x y k) :
    Stops (flagTable p) (liftCfg (Prod.mk r) x) (liftCfg (Prod.mk r) y) k := by
  refine ⟨lift_steps (p r) _ _ ?_ h.1,by rw [flag_step,h.2]; rfl⟩
  intro u v e
  rw [flag_step,e]
  rfl

#print axioms flag_step
#print axioms flag_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
