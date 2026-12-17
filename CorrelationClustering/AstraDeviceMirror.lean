import CorrelationClustering.AstraDeviceLowerRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {C : Type} [Fintype C]

def swapEnds {α : Type} (x : Four α) : Four α := (x.2.2.2,x.2.1,x.2.2.1,x.1)

def mirrorCfg (a : Config C) : Config C := (a.1,swapEnds a.2)

def mirrorTable (p : Table C) : Table C :=
  fun c tops => (p c (swapEnds tops)).map fun r => (r.1,swapEnds r.2)

theorem mirror_step (p : Table C) (a : Config C) :
    step (mirrorTable p) (mirrorCfg a) = (step p a).map mirrorCfg := by
  obtain ⟨q,x,y,z,v⟩ := a
  simp only [step,mirrorTable,mirrorCfg,swapEnds]
  cases h : p q (x.head?,y.head?,z.head?,v.head?) with
  | none => rfl
  | some r => obtain ⟨c,i,j,k,l⟩ := r; rfl

#print axioms mirror_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {C : Type} [Fintype C]

theorem mirror_stops {p : Table C} {a b : Config C} {i : ℕ} (h : Stops p a b i) :
    Stops (mirrorTable p) (mirrorCfg a) (mirrorCfg b) i := by
  refine ⟨?_,by rw [mirror_step,h.2]; rfl⟩
  have g := h.1
  clear h
  induction i generalizing a with
  | zero => rw [drive] at g; cases g; rfl
  | succ i ih =>
    rw [drive,mirror_step]
    rw [drive] at g
    cases e : step p a with
    | none => simp [e] at g
    | some c =>
      simp only [e,Option.some_bind] at g
      exact ih g

#print axioms mirror_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
