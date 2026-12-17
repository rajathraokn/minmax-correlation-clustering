import CorrelationClustering.AstraDeviceStampWord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def chosenTick (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :=
  let xs := List.finRange n
  let T := (enumerate xs S).toFinset
  (meterScan (indexedScore xs get T T u k m) (ticks m)).1.1.1.getD 0

def stampTape (n c j : ℕ) (v : Tape) :=
  spreadBlock n c (stampWord j) (spreadBlock n c (stampRing j) v)

theorem stamp_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u k : ℕ) (v : Tape) :
    replyThresholds (gridQueries get S m u k) v =
      stampTape n S.card (chosenTick get S m u k) v := by
  unfold gridQueries
  dsimp only
  rw [stamp_pick,stamp_flag,List.length_reverse,List.length_finRange,
    (grid_centers get S m u k).1]
  rfl

theorem stamp_length (qs : List RadiusQuery) :
    (replyThresholds qs []).length ≤ limitWork qs := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [replyThresholds,replyThreshold,List.length_cons,protect_length,List.length_reverse,
      Nat.size_eq_bits_len,show limitWork (q::qs) = limitFee q+2+limitWork qs from rfl]
    have h : q.2.natAbs.size ≤ radiusWidth q := Nat.le_add_left _ _
    unfold limitFee
    omega

def stampCost (n c j : ℕ) :=
  spreadWork n c (spreadCell c (stampWord j)) (spreadCell c (stampRing j))

theorem stamp_rate (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n))
    (m u k : ℕ) :
    stampCost n S.card (chosenTick get S m u k)+1 ≤ 20*limitWork (gridQueries get S m u k) := by
  have h := stamp_length (gridQueries get S m u k)
  rw [stamp_grid] at h
  apply le_trans _ (Nat.mul_le_mul_left 20 h)
  exact spread_charge n S.card _ _ hn (Nat.succ_pos _) (Nat.succ_pos _)

#print axioms stamp_grid
#print axioms stamp_length
#print axioms stamp_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
