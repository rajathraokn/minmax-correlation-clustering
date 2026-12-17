import CorrelationClustering.AstraDeviceStampGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def stampHead (c j : ℕ) (t : Tape) :=
  protect (spreadCell c (stampRing j)) (protect (spreadCell c (stampWord j)) t)

def stampCount (n c : ℕ) (z : Tape) := spreadCount n c (spreadCount n c z)

theorem stamp_batch (n c j : ℕ) (a t z v : Tape) :
    Stops spreadPair (.inl (.inl (.inl (.inl .start))),a,stampHead c j t,stampCount n c z,v)
      (.inr (.inr .done),a,t,z,stampTape n c j v) (stampCost n c j) := by
  have h := spread_pair n c (spreadCell c (stampWord j)) (spreadCell c (stampRing j)) a t z v
  rw [spread_empty,spread_empty] at h
  exact h

def stampInput (cs : List (Fin n)) (row : List ℚ) (j Z : ℕ) (t z v : Tape) : Four Tape :=
  let y := false::protect (writtenIds cs [false]).reverse t
  let u := protect (countBlock n Z []).reverse y
  ([false,false],stampHead cs.length j (UnitBox.wireRow row ++ false::u),
    stampCount n cs.length (false::false::false::z),false::v)

theorem stamp_input (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u k Z : ℕ) (row : List ℚ) (t z v : Tape) :
    let cs := gridCenters get S m u k
    let j := chosenTick get S m u k
    Stops spreadPair (.inl (.inl (.inl (.inl .start))),stampInput cs row j Z t z v)
      (.inr (.inr .done),gatherInput cs row (gridQueries get S m u k) Z t z v)
      (stampCost n S.card j) := by
  intro cs j
  have len : cs.length = S.card := (grid_centers get S m u k).1
  unfold stampInput gatherInput
  dsimp only
  rw [len,stamp_grid]
  exact stamp_batch n S.card j _ _ _ _

#print axioms stamp_batch
#print axioms stamp_input
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
