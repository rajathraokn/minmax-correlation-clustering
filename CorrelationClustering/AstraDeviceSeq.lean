import CorrelationClustering.AstraDevice

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q R : Type} [Fintype Q] [Fintype R]

def liftCfg (f : Q → R) (c : Config Q) : Config R := (f c.1,c.2)

theorem lift_steps (p : Table Q) (q : Table R) (f : Q → R)
    (link : ∀ a b, step p a = some b → step q (liftCfg f a) = some (liftCfg f b))
    {i : ℕ} {a b : Config Q} (h : drive p i a = some b) :
    drive q i (liftCfg f a) = some (liftCfg f b) := by
  induction i generalizing a with
  | zero => simp [drive] at h; rw [h]; rfl
  | succ i ih =>
    rw [drive] at h ⊢
    cases e : step p a with
    | none => simp [e] at h
    | some c =>
      rw [link a c e]
      simp only [e,Option.some_bind] at h
      exact ih h

#print axioms lift_steps
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q R : Type} [Fintype Q] [Fintype R]

/-- At the first halt make one charged jump, preserving all four stacks.
The next control state may depend only on the finite exit state. -/
def seqTable (p : Table Q) (q : Table R) (next : Q → R) : Table (Sum Q R)
  | .inl a, t =>
    match p a t with
    | some (b,e) => some (.inl b,e)
    | none => some (.inr (next a),.stay,.stay,.stay,.stay)
  | .inr a, t => (q a t).map fun z => (.inr z.1,z.2)

theorem left_step (p : Table Q) (q : Table R) (next : Q → R) (a b : Config Q)
    (h : step p a = some b) :
    step (seqTable p q next) (liftCfg Sum.inl a) = some (liftCfg Sum.inl b) := by
  obtain ⟨i,x,y,u,v⟩ := a
  simp only [step,liftCfg,seqTable] at h ⊢
  cases e : p i (x.head?,y.head?,u.head?,v.head?) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨j,l,m,r,s⟩ := z
    simp [e] at h
    subst b
    rfl

#print axioms left_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q R : Type} [Fintype Q] [Fintype R]

theorem right_step (p : Table Q) (q : Table R) (next : Q → R) (a : Config R) :
    step (seqTable p q next) (liftCfg Sum.inr a) =
      (step q a).map (liftCfg Sum.inr) := by
  obtain ⟨i,x,y,u,v⟩ := a
  simp only [step,liftCfg,seqTable]
  cases q i (x.head?,y.head?,u.head?,v.head?) with
  | none => rfl
  | some z => obtain ⟨j,l,m,r,s⟩ := z; rfl

#print axioms right_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q R : Type} [Fintype Q] [Fintype R]

theorem seq_stops {p : Table Q} {q : Table R} (next : Q → R)
    {a b : Config Q} {c : Config R} {i j : ℕ}
    (h : Stops p a b i) (g : Stops q (next b.1,b.2) c j) :
    Stops (seqTable p q next) (liftCfg Sum.inl a) (liftCfg Sum.inr c) (i+1+j) := by
  have l := lift_steps p _ _ (left_step p q next) h.1
  have r := lift_steps q (seqTable p q next) Sum.inr
    (fun x y e => by rw [right_step,e]; rfl) g.1
  refine ⟨?_,by rw [right_step,g.2]; rfl⟩
  rw [Nat.add_assoc,drive_join _ l,Nat.add_comm 1 j,drive]
  have jump : step (seqTable p q next) (liftCfg Sum.inl b) =
      some (liftCfg Sum.inr (next b.1,b.2)) := by
    have stop := h.2
    obtain ⟨w,x,y,u,v⟩ := b
    simp only [step,liftCfg,seqTable] at stop ⊢
    cases e : p w (x.head?,y.head?,u.head?,v.head?) with
    | none => rfl
    | some z => obtain ⟨i,l,m,t,s⟩ := z; simp [e] at stop
  rw [jump]
  exact r

#print axioms seq_stops
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
