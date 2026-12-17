import CorrelationClustering.AstraDeviceParcel

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Cost of one item of length `n` with a header of length `m`. -/
def parcelCost (n m : ℕ) : ℕ := 3 * n + 6 * m + 6

theorem parcel_one (x y a t z v : Tape) :
    drive parcel (parcelCost x.length y.length)
        (ParcelPC.next, a, protect y t, z, true :: protect x.reverse v)
      = some (ParcelPC.next, true :: a, protect y t,
          protect y.reverse (protect x (true :: z)), v) := by
  have h1 : drive parcel 2 (ParcelPC.next, a, protect y t, z, true :: protect x.reverse v)
      = some (ParcelPC.tag, a, protect y t, protect [] (true :: z), protect x.reverse v) := rfl
  have h2 := parcel_tag a (protect y t) v x.reverse [] (true :: z)
  have h3 := parcel_copy t v y [] a [] (protect x (true :: z))
  have h4 := parcel_back a (protect y.reverse (protect x (true :: z))) v y.reverse [] t
  have h5 : drive parcel 1
      (ParcelPC.bump, a, protect y t, protect y.reverse (protect x (true :: z)), v)
      = some (ParcelPC.next, true :: a, protect y t,
          protect y.reverse (protect x (true :: z)), v) := rfl
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h2 h3 h4
  have e : parcelCost x.length y.length
      = 2 + ((3 * x.length + 1) + ((3 * y.length + 1) + ((3 * y.length + 1) + 1))) := by
    unfold parcelCost
    omega
  rw [e, drive_join parcel h1, drive_join parcel h2, drive_join parcel h3,
    drive_join parcel h4, h5]

#print axioms parcel_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
