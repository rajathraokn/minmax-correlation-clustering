import CorrelationClustering.AstraDevicePricingRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def fitField (xs ys : Tape) := xs ++ List.replicate (ys.length-xs.length) false

theorem repack_field (x y : ℕ) :
    fitField x.bits y.bits = Bits.field (max x.size y.size) x := by
  have eq (s : Tape) : residueValue s = UnitBox.wireNat s := by
    induction s with
    | nil => rfl
    | cons b s ih => rw [residueValue,UnitBox.wireNat,ih]
  have h := residue_digits (fitField x.bits y.bits)
  unfold fitField at *
  rw [bridge_pad,eq,UnitBox.wire_nat,List.length_append,List.length_replicate,
    Nat.size_eq_bits_len,Nat.size_eq_bits_len] at h
  simp only [Nat.size_eq_bits_len]
  rw [show x.size + (y.size-x.size) = max x.size y.size by omega] at h
  exact h.symm

def storageWord (key : Tape) (q : ℚ) :=
  let u := q.num.natAbs.bits
  let v := q.den.bits
  true::UnitBox.wirePair key (decide (q.num ≤ 0)::
    UnitBox.wirePair (fitField u v) (UnitBox.wirePair (fitField v u).reverse []))

theorem repack_cell (key : Tape) (q : ℚ) (t : Tape) :
    storageWord key q ++ t = cellTape key q t := by
  simp only [storageWord,repack_field,reply_pair,cellTape,digits,protect,List.cons_append,
    List.append_assoc,List.nil_append]
  rw [max_comm q.den.size]

def storageKeys (n : ℕ) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => paddedId n i ++ paddedId n j

theorem repack_keys (read : Query (Fin n)) :
    storageKeys n = ((savedRows read).reverse.map cellKey) := by
  simp only [savedRows,assembleRows_spec,List.reverse_reverse,List.map_map]
  rw [storageKeys,← List.map_coe_finRange,List.flatMap_map]
  simp only [List.map_map,Function.comp_def,cellKey,matrixItem,bridge_id]
  have aux (xs ys : List (Fin n)) :
      (xs.flatMap fun i => ys.map fun j => wordBits (some i) ++ wordBits (some j)) =
        (xs.product ys).map fun p => wordBits (some p.1) ++ wordBits (some p.2) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change _ = (ys.map (Prod.mk x) ++ xs.product ys).map _
      simp only [List.flatMap_cons,ih,List.map_append,List.map_map,Function.comp_def]
  exact aux _ _

def storageFold (xs : List Tape) := xs.foldl (fun t w => w ++ t) [false]

theorem repack_fold (rows : MatrixEntries n) :
    storageFold (((rows.map cellKey).zip (rows.map fun p => p.2.1)).map
      (fun p => storageWord p.1 p.2)) = storedRows rows.reverse := by
  induction rows using List.reverseRecOn with
  | nil => rfl
  | append_singleton rows x ih =>
    rw [List.zip_map'] at ih ⊢
    simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,
      List.reverse_append,List.reverse_singleton,Function.comp_def,storedRows,List.cons_append,List.nil_append] at ih ⊢
    unfold storageFold at ih ⊢
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,repack_cell]

def storageMatrix (n : ℕ) (qs : List ℚ) :=
  storageFold (((storageKeys n).zip qs).map fun p => storageWord p.1 p.2)

theorem repack_matrix (read : Query (Fin n)) :
    storageMatrix n (denseRows read) = matrixInput read := by
  have e : (savedRows read).reverse.map (fun p => p.2.1) = denseRows read := by
    rw [List.map_reverse,stored_values,List.reverse_reverse]
    rfl
  rw [storageMatrix,repack_keys read,← e,repack_fold,List.reverse_reverse,matrixInput]

#print axioms repack_field
#print axioms repack_cell
#print axioms repack_keys
#print axioms repack_fold
#print axioms repack_matrix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
