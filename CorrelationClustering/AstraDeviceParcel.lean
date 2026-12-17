import CorrelationClustering.AstraDeviceCentreBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ParcelPC
  | next | seal | tag | bit | mark | copy | cbit | cmark | back | bbit | bmark | bump
  deriving DecidableEq, Fintype

/-- Copy the header via stack one, preserving the unary counter below it. -/
def parcel : Table ParcelPC := fun q h =>
  match q, h with
  | .next, (_, _, _, some true) => some (.seal, .stay, .stay, .push true, .pop)
  | .seal, _ => some (.tag, .stay, .stay, .push false, .stay)
  | .tag, (_, _, _, some true) => some (.bit, .stay, .stay, .stay, .pop)
  | .tag, (_, _, _, some false) => some (.copy, .push false, .stay, .push false, .pop)
  | .bit, (_, _, _, some b) => some (.mark, .stay, .stay, .push b, .pop)
  | .mark, _ => some (.tag, .stay, .stay, .push true, .stay)
  | .copy, (_, some true, _, _) => some (.cbit, .stay, .pop, .stay, .stay)
  | .copy, (_, some false, _, _) => some (.back, .stay, .stay, .stay, .stay)
  | .cbit, (_, some b, _, _) => some (.cmark, .push b, .pop, .push b, .stay)
  | .cmark, _ => some (.copy, .push true, .stay, .push true, .stay)
  | .back, (some true, _, _, _) => some (.bbit, .pop, .stay, .stay, .stay)
  | .back, (some false, _, _, _) => some (.bump, .pop, .stay, .stay, .stay)
  | .bbit, (some b, _, _, _) => some (.bmark, .pop, .push b, .stay, .stay)
  | .bmark, _ => some (.back, .stay, .push true, .stay, .stay)
  | .bump, _ => some (.next, .push true, .stay, .stay, .stay)
  | _, _ => none

theorem parcel_three (c : Bool) (r : Tape) :
    3 * (c :: r).length + 1 = 3 + (3 * r.length + 1) := by
  show 3 * (r.length + 1) + 1 = _
  omega

#print axioms parcel_three
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem parcel_tag (a b v : Tape) (r l s : Tape) :
    drive parcel (3 * r.length + 1) (ParcelPC.tag, a, b, protect l s, protect r v)
      = some (ParcelPC.copy, protect [] a, b, protect [] (protect (r.reverse ++ l) s), v) := by
  induction r generalizing l s with
  | nil => rfl
  | cons c r ih =>
    have h : drive parcel 3 (ParcelPC.tag, a, b, protect l s, protect (c :: r) v)
        = some (ParcelPC.tag, a, b, protect (c :: l) s, protect r v) := rfl
    rw [parcel_three, drive_join parcel h, ih (c :: l) s]
    simp [List.reverse_cons, List.append_assoc]

#print axioms parcel_tag
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem parcel_copy (t v : Tape) (r l s k w : Tape) :
    drive parcel (3 * r.length + 1) (ParcelPC.copy, protect l s, protect r t, protect k w, v)
      = some (ParcelPC.back, protect (r.reverse ++ l) s, protect [] t,
          protect (r.reverse ++ k) w, v) := by
  induction r generalizing l s k w with
  | nil => rfl
  | cons c r ih =>
    have h : drive parcel 3 (ParcelPC.copy, protect l s, protect (c :: r) t, protect k w, v)
        = some (ParcelPC.copy, protect (c :: l) s, protect r t, protect (c :: k) w, v) := rfl
    rw [parcel_three, drive_join parcel h, ih (c :: l) s (c :: k) w]
    simp [List.reverse_cons, List.append_assoc]

#print axioms parcel_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem parcel_back (a w v : Tape) (r l s : Tape) :
    drive parcel (3 * r.length + 1) (ParcelPC.back, protect r a, protect l s, w, v)
      = some (ParcelPC.bump, a, protect (r.reverse ++ l) s, w, v) := by
  induction r generalizing l s with
  | nil => rfl
  | cons c r ih =>
    have h : drive parcel 3 (ParcelPC.back, protect (c :: r) a, protect l s, w, v)
        = some (ParcelPC.back, protect r a, protect (c :: l) s, w, v) := rfl
    rw [parcel_three, drive_join parcel h, ih (c :: l) s]
    simp [List.reverse_cons, List.append_assoc]

#print axioms parcel_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
