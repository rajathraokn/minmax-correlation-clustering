import CorrelationClustering.AstraDeviceAlignRestore

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def alignInput (cs : List (Fin n)) (qs : List RadiusQuery) (Z : ℕ) (t z v : Tape) : Four Tape :=
  let y := false::protect (writtenIds cs [false]).reverse t
  (alignDens qs,alignTops qs (protect (countBlock n Z []).reverse y),
    false::false::z,false::v)

def alignWork (n Z : ℕ) (qs : List RadiusQuery) :=
  alignTime qs+1+(2*(alignBody qs).length+1+(2*(countBlock n Z []).length+1))

theorem align_batch (cs : List (Fin n)) (qs : List RadiusQuery) (Z : ℕ) (t z v : Tape) :
    Stops alignTable (.next,alignInput cs qs Z t z v) (.done,countInput cs qs Z t z v)
      (alignWork n Z qs) := by
  let y := false::protect (writtenIds cs [false]).reverse t
  let u := protect (countBlock n Z []).reverse y
  let b := factorHeads qs (false::v)
  have g := align_rows qs u (false::false::z) (false::v)
  rw [show pushChunk (alignBody qs) (false::false::z) =
    protect (alignBody qs).reverse (false::z) from (tagged_protect _ _).symm] at g
  have h := align_restore (alignBody qs).reverse [false] u (false::z) b
  rw [List.reverse_reverse,List.length_reverse,align_body] at h
  have r := align_header (countBlock n Z []).reverse (false::signDens qs) y (false::z) b
  rw [List.reverse_reverse,List.length_reverse,align_block] at r
  exact ⟨(drive_join _ g _).trans ((drive_join _ h _).trans r),rfl⟩

theorem align_fee (q : RadiusQuery) :
    alignFee q + 2*(alignWord q).length ≤ limitFee q+2 := by
  have hw : q.2.natAbs.size ≤ radiusWidth q := Nat.le_add_left _ _
  rw [alignWord,List.length_cons,protect_length,field_length,List.length_nil]
  unfold alignFee limitFee productTime
  omega

theorem align_rate (qs : List RadiusQuery) :
    alignTime qs + 2*(alignBody qs).length ≤ limitWork qs := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [show alignBody (q::qs) = alignWord q ++ alignBody qs from rfl,List.length_append,
      show alignTime (q::qs) = alignFee q+alignTime qs from rfl,
      show limitWork (q::qs) = (limitFee q+2)+limitWork qs from rfl]
    have := align_fee q
    omega

theorem align_cap (read : Query (Fin n)) (m k Z : ℕ) :
    2*(countBlock n Z []).length+4 ≤ radixSize read m k Z ^ 6 := by
  have eq (x v : Tape) : (countFrame x v).length = 2*x.length+5+v.length := by
    change (pushChunk x (false::false::false::false::false::v)).length = _
    rw [show pushChunk x (false::false::false::false::false::v) =
      protect x.reverse (false::false::false::false::v) from (tagged_protect _ _).symm,
      protect_length,List.length_reverse]
    simp only [List.length_cons]
    omega
  rw [countBlock,eq,eq,List.length_append,List.length_replicate,field_length,field_length,
    List.length_nil]
  let H := radixSize read m k Z
  have hn : 16*((List.finRange n).length+1) ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  rw [List.length_finRange] at hn
  have hz : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have low : 524288*(Z+1) ≤ H :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))).trans hz
  have l : Z.size ≤ Z := Nat.size_le.mpr Nat.lt_two_pow_self
  have u : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  apply le_trans _ (show H ≤ H^6 from Nat.le_self_pow (by decide) _)
  omega

#print axioms align_batch
#print axioms align_fee
#print axioms align_rate
#print axioms align_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
