import CorrelationClustering.AstraDeviceLowerTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem lower_record (x : ℚ) (a t z v : Tape) :
    drive lowerTable (8*digits x+5) (.next,ratioRecord x a,t,z,v) =
      some (.next,a,t,z,strictRecord x v) := by
  let s := decide (x.num ≤ 0)
  let xs := ratioColumns x
  have p := lower_read xs s false true a t (false::z) (false::v)
  have q := lower_back (lowerColumns true xs) (decide (x.num < 0)) a t (false::z) v
  have l : xs.length = digits x := (ratio_digits x).1
  have e : (s && seenNumerator false xs) = decide (x.num < 0) := by
    rw [Bool.eq_iff_iff]
    simp only [s,seenNumerator,xs,(ratio_digits x).2.1,Bool.false_or,Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  rw [e,l] at p
  rw [(lower_columns xs true).1,l] at q
  rw [show 8*digits x+5 = 4*digits x+1+(4*digits x+2)+2 by omega]
  exact (drive_join _ p _).trans ((drive_join _ q 2).trans rfl)

#print axioms lower_record
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem lower_order (x : ℚ) (xs : List ℚ) (a : Tape) :
    ratioRecords (x::xs).reverse a = ratioRecord x (ratioRecords xs.reverse a) := by
  rw [List.reverse_cons]
  induction xs.reverse generalizing a with
  | nil => rfl
  | cons y ys ih => exact ih (ratioRecord y a)

#print axioms lower_order
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def strictRecords : List ℚ → Tape → Tape
  | [], v => v
  | x::xs, v => strictRecords xs (strictRecord x v)

def lowerWork (xs : List ℚ) := (xs.map fun x => 8*digits x+5).sum

theorem lower_list (xs : List ℚ) (a t z v : Tape) :
    drive lowerTable (lowerWork xs) (.next,ratioRecords xs.reverse a,t,z,v) =
      some (.next,a,t,z,strictRecords xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    rw [lower_order,show lowerWork (x::xs) = 8*digits x+5+lowerWork xs by simp [lowerWork],
      drive_join _ (lower_record ..)]
    exact ih (strictRecord x v)

#print axioms lower_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem lower_batch (xs : List ℚ) (a t z v : Tape) :
    Stops lowerTable (.start,ratioRecords xs.reverse (false::a),t,z,v)
      (.done,a,t,z,strictRecords xs (false::v)) (lowerWork xs+2) := by
  have h := lower_list xs (false::a) t z (false::v)
  exact ⟨(drive_join _ h 1).trans rfl,rfl⟩

#print axioms lower_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
