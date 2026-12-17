import CorrelationClustering.AstraDeviceChildZip

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def rawEntry (x : Tape) := true::protect x.reverse []

theorem child_zip_row (x y a t v : Tape) :
    drive zipRows (5*(x.length+y.length)+6) (.next,a,protect y t,[],protect x v) =
      some (.next,(rawEntry (x ++ y)).reverse ++ a,t,[],v) := by
  have step : drive zipRows 1 (.next,a,protect y t,[],protect x v) =
      some (.key,a,protect y t,[false],protect x v) := by cases x <;> rfl
  have g := child_zip_key x a (protect y t) [false] v
  have h := child_zip_value y a t (pushChunk x [false]) v
  have e : true::pushChunk y (pushChunk x [false]) = rawEntry (x ++ y) := by
    rw [← push_chunk,rawEntry,tagged_protect]; rfl
  rw [e] at h
  have r := child_zip_drain a t (rawEntry (x ++ y)) v
  rw [show (rawEntry (x ++ y)).length = 2*(x.length+y.length)+2 by
    simp only [rawEntry,List.length_cons,protect_length,List.length_reverse,List.length_append,
      List.length_nil]] at r
  rw [show 5*(x.length+y.length)+6 =
    1+(3*x.length+1+(3*y.length+1+(2*(x.length+y.length)+2+1))) by omega,
    drive_join _ step,drive_join _ g,drive_join _ h]
  exact r

#print axioms child_zip_row
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_raw_append (xs : List Tape) (t : Tape) :
    rawRows xs t = rawRows xs [] ++ t := by
  have aux (ys : List Tape) (z : Tape) :
      rawRows ys (z ++ t) = rawRows ys z ++ t := by
    induction ys generalizing z with
    | nil => rfl
    | cons x ys ih =>
      rw [rawRows,rawRows]
      simpa only [protect,List.cons_append,List.append_assoc] using ih (true::protect x.reverse z)
  exact aux xs []

#print axioms child_raw_append
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_raw_last (xs : List Tape) (x : Tape) :
    rawRows (xs ++ [x]) [] = rawEntry x ++ rawRows xs [] := by
  have aux (ys : List Tape) (t : Tape) :
      rawRows (ys ++ [x]) t = rawEntry x ++ rawRows ys t := by
    induction ys generalizing t with
    | nil => simp only [List.nil_append,rawRows,rawEntry,protect,List.append_nil,List.cons_append]
    | cons y ys ih => rw [List.cons_append,rawRows,rawRows,ih]
  exact aux xs []

#print axioms child_raw_last
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
