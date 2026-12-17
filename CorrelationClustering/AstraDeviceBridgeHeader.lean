import CorrelationClustering.AstraDeviceQueryResult

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem bridge_pad (xs : Tape) (w : ℕ) :
    residueValue (xs ++ List.replicate w false) = residueValue xs := by
  induction xs with
  | nil =>
    induction w with
    | zero => rfl
    | succ w ih => simp [List.replicate_succ,residueValue] at ih ⊢; exact ih
  | cons b xs ih => rw [List.cons_append,residueValue,ih,residueValue]

def paddedId (n i : ℕ) :=
  (i+1).bits ++ List.replicate ((n+1).bits.length-(i+1).bits.length) false

theorem bridge_id (i : Fin n) : paddedId n i.val = wordBits (some i) := by
  have eq (x : Tape) : residueValue x = UnitBox.wireNat x := by
    induction x with
    | nil => rfl
    | cons b x ih => rw [residueValue,UnitBox.wireNat,ih]
  have h := residue_digits (paddedId n i.val)
  have le : (i.val+1).size ≤ (n+1).size :=
    Nat.size_le.mpr (lt_of_le_of_lt (by omega) (Nat.lt_size_self (n+1)))
  rw [← Nat.size_eq_bits_len,← Nat.size_eq_bits_len] at le
  unfold paddedId at h
  rw [bridge_pad,eq,UnitBox.wire_nat,List.length_append,List.length_replicate,
    Nat.add_sub_of_le le,Nat.size_eq_bits_len] at h
  unfold paddedId
  rw [Nat.size_eq_bits_len]
  exact h.symm

def streamIds (n : ℕ) (cs : List ℕ) :=
  cs.foldl (fun t i => UnitBox.wirePair (paddedId n i) t) [false]

theorem bridge_ids (cs : List (Fin n)) :
    streamIds n (cs.map Fin.val) = writtenIds cs [false] := by
  unfold streamIds
  suffices ∀ z, (cs.map Fin.val).foldl (fun t i => UnitBox.wirePair (paddedId n i) t) z =
      writtenIds cs z from this _
  induction cs with
  | nil => intro z; rfl
  | cons c cs ih =>
    intro z
    rw [List.map_cons,List.foldl_cons,ih,bridge_id,reply_pair,writtenIds]

def streamCount (x t : List Bool) :=
  UnitBox.wirePair x.reverse (false::false::false::false::t)

theorem bridge_count (x t : Tape) : streamCount x t = countFrame x t := by
  rw [streamCount,reply_pair,tagged_protect]
  rfl

def streamHeader (n c Z : ℕ) (ids row : List Bool) :=
  let counts := streamCount (List.replicate 7 false ++ Z.bits) (streamCount n.bits [])
  let tally := streamCount n.bits (streamCount c.bits [])
  let rest := UnitBox.wirePair counts.reverse [false] ++ UnitBox.wirePair ids.reverse []
  UnitBox.wirePair tally.reverse (row ++ false::rest)

theorem bridge_stream (n c Z : ℕ) (ids row t : Tape) :
    streamHeader n c Z ids row ++ t =
      tallyHeader n c (row ++ false::protect (countBlock n Z []).reverse
        (false::protect ids.reverse t)) := by
  simp only [streamHeader,bridge_count,tallyHeader,tallyWord,countBlock,reply_bits,reply_pair,
    tagged_protect,List.append_assoc,List.cons_append,List.nil_append]

def headerResult (k K Z : ℕ) (bs : List Bool) (xs : List ℚ) :=
  let cs := orderedIds k K Z bs xs
  streamHeader bs.length cs.length Z (streamIds bs.length cs)
    (UnitBox.wireRow (orderedRow k K Z bs xs))

def controllerWord (k K Z : ℕ) (bs : List Bool) (xs : List ℚ) :=
  UnitBox.wirePair (headerResult k K Z bs xs)
    (flagResult k K Z bs xs ++ [false,false,false,false])

theorem bridge_header (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (k K Z : ℕ) (t z v : Tape) :
    let get := (meterMatrix (List.finRange n) (slotQuery r x fee)).1
    let cs := gridCenters get S (count K Z).1 (scaleWord k Z).1.1 k
    let row := (gridSlots (slotAddress r) cs).map (slotValue x)
    ([false,false,false],headerResult k K Z (packedMask S) (List.ofFn x) ++ t,
      flagResult k K Z (packedMask S) (List.ofFn x) ++ false::false::false::false::z,false::v) =
      flagsInput cs row (flagResult k K Z (packedMask S) (List.ofFn x)) Z t z v := by
  intro get cs row
  have len : (packedMask S).length = n := by simp [packedMask]
  simp only [headerResult,orderedRow,len,win_flags r x fee,bridge_ids,List.length_map,
    query_row,bridge_stream]
  rfl

#print axioms bridge_pad
#print axioms bridge_id
#print axioms bridge_ids
#print axioms bridge_count
#print axioms bridge_stream
#print axioms bridge_header
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
