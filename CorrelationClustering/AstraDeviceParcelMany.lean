import CorrelationClustering.AstraDeviceParcelOne

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Input items in forward order on stack 4, terminated by `false`. -/
def parcelIn : List Tape → Tape → Tape
  | [], v => false :: v
  | x :: xs, v => true :: protect x.reverse (parcelIn xs v)

/-- Accumulated contents of stack 3. -/
def parcelOut (y : Tape) : List Tape → Tape → Tape
  | [], z => z
  | x :: xs, z => parcelOut y xs (protect y.reverse (protect x (true :: z)))

/-- Total cost for a list of items with header length `m`. -/
def parcelTotal (m : ℕ) : List Tape → ℕ
  | [] => 0
  | x :: xs => parcelCost x.length m + parcelTotal m xs

theorem parcel_unary (a : Tape) (n : ℕ) : unary (n + 1) ++ a = unary n ++ true :: a := by
  rw [show unary (n+1) = unary n ++ [true] by unfold unary; rw [List.replicate_add]; rfl,
    List.append_assoc,List.singleton_append]

#print axioms parcel_unary
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem parcel_many (y t v : Tape) (xs : List Tape) (a z : Tape) :
    drive parcel (parcelTotal y.length xs) (ParcelPC.next, a, protect y t, z, parcelIn xs v)
      = some (ParcelPC.next, unary xs.length ++ a, protect y t, parcelOut y xs z, false :: v) := by
  induction xs generalizing a z with
  | nil => rfl
  | cons x xs ih =>
    show drive parcel (parcelCost x.length y.length + parcelTotal y.length xs)
        (ParcelPC.next, a, protect y t, z, true :: protect x.reverse (parcelIn xs v))
      = some (ParcelPC.next, unary (xs.length + 1) ++ a, protect y t,
          parcelOut y xs (protect y.reverse (protect x (true :: z))), false :: v)
    rw [drive_join parcel (parcel_one x y a t z (parcelIn xs v)), ih,
      parcel_unary a xs.length]

#print axioms parcel_many
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem parcel_count (m : ℕ) (xs : List Tape) :
    parcelTotal m xs = 3 * (xs.map List.length).sum + (6 * m + 6) * xs.length := by
  induction xs with
  | nil => simp [parcelTotal]
  | cons x xs ih =>
    simp only [parcelTotal, parcelCost, List.map_cons, List.sum_cons, List.length_cons,
      ih]
    ring

#print axioms parcel_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem parcel_closed (y t v : Tape) (xs : List Tape) (a z : Tape) :
    drive parcel (3 * (xs.map List.length).sum + (6 * y.length + 6) * xs.length)
        (ParcelPC.next, a, protect y t, z, parcelIn xs v)
      = some (ParcelPC.next, unary xs.length ++ a, protect y t, parcelOut y xs z, false :: v) := by
  have h := parcel_many y t v xs a z
  rwa [parcel_count] at h

#print axioms parcel_closed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
