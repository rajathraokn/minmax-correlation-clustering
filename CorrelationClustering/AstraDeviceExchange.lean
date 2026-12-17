import CorrelationClustering.AstraDeviceSaveRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

def exchange (c : Config Q) : Config Q := (c.1,c.2.1,c.2.2.2.2,c.2.2.2.1,c.2.2.1)

def exchangeTable (p : Table Q) : Table Q
  | q, (a,t,z,v) => (p q (a,v,z,t)).map fun r =>
    (r.1,r.2.1,r.2.2.2.2,r.2.2.2.1,r.2.2.1)

theorem exchange_step (p : Table Q) (c : Config Q) :
    step (exchangeTable p) (exchange c) = (step p c).map exchange := by
  obtain ⟨q,a,t,z,v⟩ := c
  simp only [step,exchange,exchangeTable]
  cases p q (a.head?,t.head?,z.head?,v.head?) with
  | none => rfl
  | some r => rfl

#print axioms exchange_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

theorem exchange_run {p : Table Q} {c d : Config Q} {i : ℕ} (h : Stops p c d i) :
    Stops (exchangeTable p) (exchange c) (exchange d) i := by
  have lift_steps_exchange {j : ℕ} {u : Config Q} (g : drive p j u = some d) :
      drive (exchangeTable p) j (exchange u) = some (exchange d) := by
    induction j generalizing u with
    | zero =>
      simp only [drive,Option.some.injEq] at g
      rw [g]
      rfl
    | succ j ih =>
      rw [drive] at g ⊢
      rw [exchange_step]
      cases e : step p u with
      | none => simp [e] at g
      | some x =>
        simp only [e,Option.bind_some] at g
        exact ih g
  refine ⟨lift_steps_exchange h.1,by rw [exchange_step,h.2]; rfl⟩

#print axioms exchange_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def savePair := seqTable (exchangeTable saveTable) saveTable (fun _ => SavePC.start)

theorem save_pair (a t z v : Tape) :
    Stops savePair (.inl .start,a,t,z,v) (.inr .done,a,t,protect v (protect t z),v)
      (5*t.length+3+1+(5*v.length+3)) := by
  exact seq_stops (q := saveTable) (fun _ => SavePC.start)
    (exchange_run (save_rows a v z t)) (save_rows a t (protect t z) v)

#print axioms save_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
