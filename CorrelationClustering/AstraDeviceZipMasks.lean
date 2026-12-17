import CorrelationClustering.AstraDeviceChildFromOneMask

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive ZipMasksPC where
  | start | rows | data | first | tag | done
  deriving Fintype

/-- Pair the original masks, keeping the older contents of all four stacks. -/
def zipMasks : Table ZipMasksPC
  | .start, _ => some (.rows,.stay,.stay,.stay,.push false)
  | .rows, (some true,some true,_,_) => some (.data,.pop,.pop,.stay,.stay)
  | .rows, (some false,some false,_,_) => some (.done,.pop,.pop,.stay,.stay)
  | .data, (_,some b,_,_) => some (.first,.stay,.pop,.stay,.push b)
  | .first, (some b,_,_,_) => some (.tag,.pop,.stay,.stay,.push b)
  | .tag, _ => some (.rows,.stay,.stay,.stay,.push true)
  | _, _ => none

theorem zip_masks_rows (s u : Fin n → Bool) (xs ys : List (Fin n)) (a t z v : Tape) :
    Stops zipMasks (.rows,protect (xs.map s) a,protect (xs.map u) t,z,bitPairs s u ys ++ v)
      (.done,a,t,z,bitPairs s u (xs.reverse ++ ys) ++ v) (4*xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons i xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(xs.length+1)+1 = 4*xs.length+1+4 by omega]
    exact ⟨(ih (i::ys)).1,rfl⟩

#print axioms zip_masks_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem zip_masks_run (S U : Finset (Fin n)) (a t z v : Tape) :
    Stops zipMasks (.start,protect (packedMask S) a,protect (packedMask U) t,z,v)
      (.done,a,t,z,maskFeed S U ++ v) (4*n+2) := by
  have h := zip_masks_rows (maskBit S) (maskBit U) (List.finRange n) [] a t z v
  rw [List.length_finRange,List.append_nil] at h
  exact ⟨h.1,rfl⟩

#print axioms zip_masks_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
