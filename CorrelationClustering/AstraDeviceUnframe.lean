import CorrelationClustering.AstraDeviceLoadRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive DropPC where
  | mask | bit | rows | data | done
  deriving Fintype

/-- Drop the first scan's two output frames and its two empty frames.
The underlying input for the second scan is left intact. -/
def dropFrames : Table DropPC
  | .mask, (some true,_,_,_) => some (.bit,.pop,.stay,.stay,.stay)
  | .bit, _ => some (.mask,.pop,.stay,.stay,.stay)
  | .mask, _ => some (.rows,.pop,.stay,.pop,.pop)
  | .rows, (_,some true,_,_) => some (.data,.stay,.pop,.stay,.stay)
  | .data, _ => some (.rows,.stay,.pop,.stay,.stay)
  | .rows, _ => some (.done,.stay,.pop,.stay,.stay)
  | .done, _ => none

theorem drop_mask (x y a b c d : Tape) :
    drive dropFrames (2*x.length+1) (.mask,protect x a,protect y b,false::c,false::d) =
      some (.rows,a,protect y b,c,d) := by
  induction x with
  | nil => rfl
  | cons _ x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    exact ih

#print axioms drop_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem drop_rows (y a b c d : Tape) :
    Stops dropFrames (.rows,a,protect y b,c,d) (.done,a,b,c,d) (2*y.length+1) := by
  induction y with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ y ih =>
    rw [List.length_cons,show 2*(y.length+1)+1 = (2*y.length+1)+1+1 by omega]
    exact ⟨ih.1,rfl⟩

#print axioms drop_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem drop_frames (x y : Tape) (s : Four Tape) :
    Stops dropFrames (.mask,zip4 protect (x,y,[],[]) s) (.done,s)
      (2*x.length+1+(2*y.length+1)) := by
  obtain ⟨a,b,c,d⟩ := s
  exact stops_after (drop_mask x y a b c d) (drop_rows y a b c d)

#print axioms drop_frames
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

/-- A missing entry point represents a skipped call. -/
def optionalCall (p : Table Q) : Table (Option Q)
  | none, _ => none
  | some q, t => (p q t).map fun z => (some z.1,z.2)

theorem optional_step (p : Table Q) (a : Config Q) :
    step (optionalCall p) (liftCfg some a) = (step p a).map (liftCfg some) := by
  obtain ⟨i,x,y,u,v⟩ := a
  simp only [step,liftCfg,optionalCall]
  cases p i (x.head?,y.head?,u.head?,v.head?) <;> rfl

#print axioms optional_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem optional_stops {p : Table Q} {a b : Config Q} {k : ℕ} (h : Stops p a b k) :
    Stops (optionalCall p) (liftCfg some a) (liftCfg some b) k := by
  refine ⟨lift_steps p _ _ ?_ h.1,by rw [optional_step,h.2]; rfl⟩
  intro x y e
  rw [optional_step,e]
  rfl

#print axioms optional_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
