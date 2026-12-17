import CorrelationClustering.AstraDeviceReclaim

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def idStream : List (Fin n) → Tape → Tape
  | [], z => z
  | i::is, z => protect (wordBits (some i)) (idStream is z)

theorem reclaim_append (xs ys : List (Fin n)) (z : Tape) :
    idStream (xs ++ ys) z = idStream xs (idStream ys z) := by
  induction xs <;> simp_all [idStream]

#print axioms reclaim_append
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem reclaim_written (xs : List (Fin n)) (z : Tape) :
    idStream xs.reverse z = writtenIds xs z := by
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih => rw [List.reverse_cons,reclaim_append,ih]; rfl

#print axioms reclaim_written
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem reclaim_rows (rows : BitRows n) (ids : List (Fin n)) (a z v : Tape)
    (len : rows.length = ids.length) :
    drive reclaim ((keyIndex rows []).length+(idStream ids []).length)
      (.next,a,keyIndex rows [],idStream ids z,v) =
        some (.next,(idStream ids []).reverse ++ a,[],z,v) := by
  induction rows generalizing ids a with
  | nil =>
    cases ids with
    | nil => rfl
    | cons => simp at len
  | cons p rows ih =>
    obtain ⟨j,x⟩ := p
    cases ids with
    | nil => simp at len
    | cons i ids =>
      have g := ih ids (logged (wordBits (some i)) a) (by simpa using len)
      rw [keyIndex,idStream,idStream,protect_length,protect_length,protect_length,
        show 2*x.length+1+(2*(idField j).length+1+(keyIndex rows []).length)+
          (2*(wordBits (some i)).length+1+(idStream ids []).length) =
          2*x.length+1+(2*(idField j).length+1+(2*(wordBits (some i)).length+1+
          ((keyIndex rows []).length+(idStream ids []).length))) by omega,
        drive_join _ (reclaim_key ..),drive_join _ (reclaim_id ..),
        drive_join _ (reclaim_label ..)]
      simpa [protect,logged] using g

#print axioms reclaim_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
