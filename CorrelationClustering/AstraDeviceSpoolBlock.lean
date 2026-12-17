import CorrelationClustering.AstraDeviceSweepGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem spool_rows (rs : List (Fin n × Option (Fin n) × ℕ)) (z : Tape) :
    (rawRows (rs.map (wireRow id)) z).length =
      rs.length * (4*labelWidth n+2) + z.length := by
  induction rs generalizing z with
  | nil => simp [rawRows]
  | cons r rs ih =>
    rw [List.map_cons,rawRows,ih,List.length_cons]
    simp only [List.length_cons,protect_length,List.length_reverse,wireRow,
      List.length_append,field_length]
    ring

def spoolStride (n : ℕ) := n*(4*labelWidth n+2)+2*n+3

theorem spool_block (a : CenterSource n (List.finRange n).length × Finset (Fin n)) (z : Tape) :
    (blocksFeed (passBlocks [a]) z).length = spoolStride n + z.length := by
  simp only [passBlocks,List.map_cons,List.map_nil,blocksFeed,blockFeed,List.length_cons,
    spool_rows,a.1.property,protect_length,List.length_reverse,packedMask,List.length_map,
    List.length_finRange,spoolStride]
  omega

#print axioms spool_rows
#print axioms spool_block
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
