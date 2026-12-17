import CorrelationClustering.AstraLinkPass
import CorrelationClustering.AstraPivotStore
import CorrelationClustering.AstraIndexTape

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {n : ℕ}

def addressBits (n r : ℕ) := (n+524288).size * (4444*r+22224)
def addressRoom (n r : ℕ) := (n+524288)^(4444*r+22224)

theorem addressBits_fit (n r : ℕ) : addressRoom n r < 2^addressBits n r := by
  rw [addressBits,pow_mul,addressRoom]
  exact Nat.pow_lt_pow_left (Nat.size_le.mp le_rfl) (by omega)

open Rate in
theorem addressBits_cost (n r : ℕ) :
    Bits.chainFee (addressBits n r) + addressBits n r ≤ (n+524288)^(r+8) := by
  let N := n+524288
  have two : 2 ≤ N := by unfold N; omega
  have smallN (i : ℕ) (h : i ≤ 22224) := small (show i ≤ N by unfold N; omega)
  have size : N.size ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have depth : r ≤ N^r := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left two r)
  have width := times (small size) (plus two (times (smallN 4444 (by decide)) depth)
    (smallN 22224 (by decide)))
  have out := plus two (plus two (times (smallN 10 (by decide)) width)
    (smallN 8 (by decide))) width
  exact out.trans (Nat.pow_le_pow_right (by omega) (by omega))

def addressWork (n r : ℕ) :=
  addressRoom n r * (Bits.chainFee (addressBits n r) + addressBits n r)

theorem addressWork_le (n r : ℕ) :
    addressWork n r ≤ (n+524288)^(4445*r+22232) := by
  have h := Rate.times (le_refl ((n+524288)^(4444*r+22224))) (addressBits_cost n r)
  rw [show 4444*r+22224+(r+8) = 4445*r+22232 by omega] at h
  exact h

theorem address_passes (n r base : ℕ) (ss : List Bits.StreamBits)
    (room : base + Bits.massBits ss + ss.length ≤ addressRoom n r) :
    let z := Bits.passes (addressBits n r) base ss
    z.1 = ss.map some ∧ z.2 ≤ addressWork n r := by
  obtain ⟨eq,le⟩ := Bits.passes_spec (addressBits n r) base ss
    ((Nat.le_add_right _ _).trans_lt (room.trans_lt (addressBits_fit _ _)))
  exact ⟨eq,le.trans (Nat.mul_le_mul_right _ (by omega : Bits.massBits ss + ss.length ≤ addressRoom n r))⟩

#print axioms addressBits_fit
#print axioms address_passes
end CorrelationClustering.Astra.Exec
