import CorrelationClustering.AstraDeviceCounterRecycle

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q : Type} [Fintype Q]

/-- A fixed pair of registers can drive repeated calls. Each cycle
returns both registers, restores the second stack and updates stack four. -/
theorem series_repeat {p : Table Q} {entry final : Q} {a z : Tape} {i : ℕ}
    (f : Tape → Tape)
    (h : ∀ t v, Stops p (entry,a,t,z,v) (final,a,t,z,f v) i)
    (m : ℕ) (t v : Tape) :
    Stops (series p entry) (.inr false,a,unary m ++ (false::t),z,v)
      (.inr true,a,t,z,f^[m] v) (m*(i+2)+1) := by
  induction m generalizing v with
  | zero => rw [Nat.zero_mul]; exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm (m*_ ),Nat.add_assoc,Function.iterate_succ_apply]
    exact stops_after (series_one (h (unary m ++ (false::t)) v)) (ih (f v))

#print axioms series_repeat
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def counterRepeat := series counterCycle (.inl .start)

theorem counter_repeat (m n : ℕ) (x t v : Tape) :
    Stops counterRepeat (.inr false,unary n,unary m ++ (false::t),x,v)
      (.inr true,unary n,t,x,(vertexStream x.length (List.range n))^[m] v)
      (m*(counterCycleCost n x.length+2)+1) := by
  exact series_repeat _ (fun t v => counter_cycle n x t v) m t v

#print axioms counter_repeat
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
