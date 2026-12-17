import CorrelationClustering.AstraDeviceFactorHeads

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def factorInput (cs : List (Fin n)) (qs : List RadiusQuery) (d : ℕ) (t z v : Tape) : Four Tape :=
  (false::signDens qs,false::(unary d ++ false::protect (writtenIds cs [false]).reverse t),
    false::(unary n ++ false::z),factorHeads qs (false::v))

theorem factor_batch (cs : List (Fin n)) (qs : List RadiusQuery) (d : ℕ) (t z v : Tape) :
    Stops factorTable (.start,factorInput cs qs d t z v)
      (.done,signInput cs qs d t z v) (factorTime qs+1) := by
  let y := false::(unary d ++ false::protect (writtenIds cs [false]).reverse t)
  let u := false::(unary n ++ false::z)
  have g := factor_heads qs (signDens qs) y u (false::v)
  exact ⟨(drive_join _ g 1).trans rfl,rfl⟩

theorem factor_rate (q : RadiusQuery) : factorFee q ≤ limitFee q+2 := by
  have cost (w x : ℕ) : digitTime w x ≤ 3*(x+w) := by
    induction w generalizing x with
    | zero => simp [digitTime]
    | succ w ih =>
      rw [digitTime]
      have := ih (x/2)
      omega
  have h := cost q.2.natAbs.size q.2.natAbs
  have hw : q.2.natAbs.size ≤ radiusWidth q := Nat.le_add_left _ _
  dsimp only [factorFee,limitFee,productTime]
  rw [Nat.mul_add q.2.natAbs]
  omega

theorem factor_work (qs : List RadiusQuery) : factorTime qs ≤ limitWork qs := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih => exact Nat.add_le_add (factor_rate q) ih

#print axioms factor_batch
#print axioms factor_rate
#print axioms factor_work
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
