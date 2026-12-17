import CorrelationClustering.AstraDeviceSim
import CorrelationClustering.AstraDeviceClass

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

abbrev BatchPC := Sum (Guard PairPC) (Option Bool)

def answer : Guard PairPC → Bool
  | .done (.inr (.inr b)) => b
  | _ => false

/-- At each true marker, enter a protected comparison. At its halt,
discard the three empty frames, then save the answer on stack three. -/
def batchTable : Table BatchPC
  | .inr none, h =>
    if h.1 == some true then
      some (.inl (.start (.inl (.inl .find))),.pop,.stay,.push false,.stay)
    else none
  | .inr (some b), _ => some (.inr none,.stay,.stay,.push b,.stay)
  | .inl q, h =>
    match guardTable pairTest q h with
    | some (r,a) => some (.inl r,a)
    | none => some (.inr (some (answer q)),.pop,.stay,.pop,.pop)

theorem batch_lift (a b : Config (Guard PairPC)) (h : step (guardTable pairTest) a = some b) :
    step batchTable (liftCfg Sum.inl a) = some (liftCfg Sum.inl b) := by
  obtain ⟨q,x⟩ := a
  rw [table_step] at h
  change step batchTable (.inl q,x) = _
  rw [table_step]
  cases e : guardTable pairTest q (top4 x) with
  | none => simp [e] at h
  | some z =>
    obtain ⟨r,y⟩ := z
    simp only [e,Option.map_some,Option.some.injEq] at h
    subst b
    simp only [batchTable,e,Option.map_some,liftCfg]

#print axioms batch_lift
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

def keys (c : Fin n) : List (Fin n) → Tape
  | [] => [false]
  | _ :: xs => true :: protect (wordBits (some c)) (keys c xs)

def candidates : List (Fin n) → Tape → Tape
  | [], mask => mask
  | x :: xs, mask => protect (wordBits (some x)).reverse (candidates xs mask)

def pending (c : Fin n) (xs : List (Fin n)) (t acc mask : Tape) : Config BatchPC :=
  (.inr none,keys c xs,protect t [],acc,candidates xs mask)

def tails (c : Fin n) (xs : List (Fin n)) (acc mask : Tape) : Four Tape :=
  (keys c xs,[],acc,candidates xs mask)

theorem batch_enter (x c : Fin n) (xs : List (Fin n)) (t acc mask : Tape) :
    drive batchTable 1 (pending c (x::xs) t acc mask) =
      some (liftCfg Sum.inl (boxed (tails c xs acc mask) (pairStart x c t))) := by
  rfl

#print axioms batch_enter
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {n : ℕ}

theorem batch_leave (c : Fin n) (xs : List (Fin n)) (t acc mask : Tape) (b : Bool) :
    drive batchTable 2 (liftCfg Sum.inl (finished (tails c xs acc mask) (pairEnd b t))) =
      some (pending c xs t (b::acc) mask) := by
  rfl

#print axioms batch_leave
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {n : ℕ}

theorem batch_step {x c : Fin n} {t : Tape} {b : Bool} {k : ℕ}
    (xs : List (Fin n)) (acc mask : Tape)
    (h : Stops pairTest (pairStart x c t) (pairEnd b t) k) :
    drive batchTable (5*k+5) (pending c (x::xs) t acc mask) =
      some (pending c xs t (b::acc) mask) := by
  have g := boxed_stops (tails c xs acc mask) h
  have f := lift_steps _ _ _ batch_lift g.1
  rw [show 5*k+5 = 1+((5*k+2)+2) by omega,drive_join _ (batch_enter x c xs t acc mask),
    drive_join _ f]
  exact batch_leave c xs t acc mask b

#print axioms batch_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
