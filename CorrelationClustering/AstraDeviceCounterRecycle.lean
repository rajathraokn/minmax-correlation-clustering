import CorrelationClustering.AstraDeviceChildFromCentres

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive RecyclePC where
  | start | move | clear | done
  deriving Fintype

/-- Recover the size register from the counter's output, leaving
the generated words above the caller's payload. -/
def counterRecycle : Table RecyclePC
  | .start, (some false,_,_,_) => some (.move,.pop,.stay,.stay,.stay)
  | .move, (_,_,_,some true) => some (.move,.push true,.stay,.stay,.pop)
  | .move, (_,_,_,some false) => some (.done,.stay,.stay,.stay,.pop)
  | .clear, (some true,_,_,_) => some (.clear,.pop,.stay,.stay,.stay)
  | .clear, (none,_,_,_) => some (.done,.push false,.stay,.push false,.stay)
  | _, _ => none

theorem counter_recycle (n : ℕ) (a t z v : Tape) :
    Stops counterRecycle (.move,a,t,z,unary n ++ (false::v))
      (.done,unary n ++ a,t,z,v) (n+1) := by
  induction n generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [parcel_unary a n]
    exact ⟨(ih (true::a)).1,rfl⟩

#print axioms counter_recycle
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem counter_clear (n : ℕ) (t z v : Tape) :
    Stops counterRecycle (.clear,unary n,t,z,v)
      (.done,[false],t,false::z,v) (n+1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨ih.1,rfl⟩

#print axioms counter_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def counterCycle := seqTable counter counterRecycle (fun _ => RecyclePC.start)
def counterCycleCost (n w : ℕ) := countCost n w+1+(n+2)

theorem counter_cycle (n : ℕ) (x t v : Tape) :
    Stops counterCycle (.inl .start,unary n,t,x,v)
      (.inr .done,unary n,t,x,vertexStream x.length (List.range n) v)
      (counterCycleCost n x.length) := by
  let y := vertexStream x.length (List.range n) v
  have g := counter_recycle n [] t x y
  rw [List.append_nil] at g
  have r : Stops counterRecycle (.start,[false],t,x,unary n ++ (false::y))
      (.done,unary n,t,x,y) (n+2) := ⟨g.1,rfl⟩
  exact seq_stops (q := counterRecycle) (fun _ => .start) (counter_run n x t v) r

#print axioms counter_cycle
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
