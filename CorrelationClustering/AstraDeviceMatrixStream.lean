import CorrelationClustering.AstraDeviceParentWidth

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rawFeed (xs : List Tape) (t : Tape) :=
  seriesFeed (fun x => protect x.reverse) xs t

def matrixFeed (xs : List Tape) (M v : Tape) :=
  seriesFeed (fun x => protect (protect x M)) xs v

def matrixRows (xs : List Tape) (M : Tape) :=
  seriesAux (fun x => protect (protect x M)) xs []

def matrixFee (M x : Tape) := 6*M.length+5*x.length+9

theorem fill_matrices (xs acc : List Tape) (M a t z v : Tape) :
    Stops fillScales (.inr false,protect M.reverse a,rawFeed xs t,z,matrixFeed acc M v)
      (.inr true,protect M.reverse a,t,z,matrixFeed (xs.reverse++acc) M v)
      ((xs.map (matrixFee M)).sum+1) := by
  induction xs generalizing acc with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have live : (matrixFeed acc M v).head?.isSome = true := by cases acc <;> rfl
    have h := one_scale x M a (rawFeed xs t) z (matrixFeed acc M v) live
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.map_cons,List.sum_cons,
      show matrixFee M x+(xs.map (matrixFee M)).sum+1 =
        6*M.length+5*x.length+7+2+((xs.map (matrixFee M)).sum+1) by unfold matrixFee; omega]
    exact stops_after (series_one h) (ih (x::acc))

theorem matrix_fee_bound (xs : List Tape) (M : Tape) :
    (xs.map (matrixFee M)).sum ≤ 3*(matrixRows xs M).length ∧
    xs.length ≤ (matrixRows xs M).length := by
  induction xs with
  | nil => simp [matrixRows,seriesAux]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,
      show matrixRows (x::xs) M = protect (protect x M) (matrixRows xs M) from rfl,
      protect_length,protect_length]
    unfold matrixFee at *
    omega

theorem stream_matrix (xs : List Tape) (M a t z v : Tape) :
    ∃ i ≤ 3*M.length+4+3*(matrixRows xs M).length,
      Stops streamLight (.inl .start,a,protect M (rawFeed xs.reverse t),z,v)
        (.inr (.inr true),protect M.reverse a,t,z,matrixFeed xs M v) i := by
  have h := prime_scan M [] a (rawFeed xs.reverse t) z (false::v)
  rw [List.append_nil] at h
  have p : Stops primeScale (.start,a,protect M (rawFeed xs.reverse t),z,v)
      (.done,protect M.reverse a,rawFeed xs.reverse t,z,false::v) (3*M.length+2) :=
    ⟨h,rfl⟩
  have g := fill_matrices xs.reverse [] M a t z v
  rw [List.reverse_reverse,List.append_nil,List.map_reverse,List.sum_reverse] at g
  have le := (matrix_fee_bound xs M).1
  exact ⟨_,by omega,seq_stops (q := fillScales) (fun _ => .inr false) p g⟩

#print axioms fill_matrices
#print axioms matrix_fee_bound
#print axioms stream_matrix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
