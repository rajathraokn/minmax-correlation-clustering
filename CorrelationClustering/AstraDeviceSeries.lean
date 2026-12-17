import CorrelationClustering.AstraDeviceCentreReserve

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

def series (p : Table Q) (entry : Q) : Table (Sum Q Bool)
  | .inr false, (_,some b,_,_) =>
    some ((if b then .inl entry else .inr true),.stay,.pop,.stay,.stay)
  | .inl r, t =>
    match p r t with
    | none => some (.inr false,.stay,.stay,.stay,.stay)
    | some (s,e) => some (.inl s,e)
  | _, _ => none

theorem series_step (p : Table Q) (entry : Q) (a b : Config Q)
    (h : step p a = some b) :
    step (series p entry) (liftCfg Sum.inl a) = some (liftCfg Sum.inl b) := by
  obtain ⟨i,x,y,u,v⟩ := a
  simp only [step,liftCfg,series] at h ⊢
  cases e : p i (x.head?,y.head?,u.head?,v.head?) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨j,l,m,r,s⟩ := z
    simp [e] at h
    subst b
    rfl

#print axioms series_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem series_one {p : Table Q} {entry final : Q} {a t z v x y u w : Tape} {i : ℕ}
    (h : Stops p (entry,a,t,z,v) (final,x,y,u,w) i) :
    drive (series p entry) (i+2) (.inr false,a,true::t,z,v) =
      some (.inr false,x,y,u,w) := by
  have g := lift_steps p _ _ (series_step p entry) h.1
  have jump : drive (series p entry) 1 (.inl final,x,y,u,w) = some (.inr false,x,y,u,w) := by
    have e := h.2
    simp only [step] at e
    cases f : p final (x.head?,y.head?,u.head?,w.head?) with
    | none => simp [drive,step,series,f,edit]
    | some s => obtain ⟨q,j,l,m,r⟩ := s; simp [f] at e
  exact (drive_join _ g 1).trans jump

#print axioms series_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
