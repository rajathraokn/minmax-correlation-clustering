import CorrelationClustering.AstraDeviceScaleOrder

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def radiusWidth (q : RadiusQuery) := digits q.1 + q.2.natAbs.size

def radiusColumns (q : RadiusQuery) :=
  pairColumns (radiusWidth q) q.1.num.natAbs (radiusLimit q)

theorem radius_columns (q : RadiusQuery) :
    let a := radiusColumns q
    a.length = radiusWidth q ∧ columnValue Prod.fst a = q.1.num.natAbs ∧
      columnValue Prod.snd a = radiusLimit q := by
  apply ratio_columns
  · exact Nat.size_le.mp (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  · have x : q.1.den < 2^digits q.1 := Nat.size_le.mp (le_max_right _ _)
    have y : q.2.natAbs < 2^q.2.natAbs.size := Nat.size_le.mp (le_refl _)
    rw [radiusWidth,pow_add,Nat.mul_comm (2^digits q.1)]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_lt_of_lt y x)

def radiusRecord (q : RadiusQuery) (a : Tape) :=
  true::radiusFree q::columnTape (radiusColumns q) a

theorem radius_record (q : RadiusQuery) (d : ℕ) (a t z v : Tape) :
    let s := unary d ++ false::t
    drive subTable (subtractCost d (radiusWidth q)) (.next,radiusRecord q a,s,z,v) =
      some (.next,a,s,z,radiusRaw q d::v) := by
  have h := subtract_run d (radiusColumns q) (radiusFree q) a t z v
  obtain ⟨l,e,g⟩ := radius_columns q
  simp only [l,withinColumns,e,g] at h
  exact h

def radiusRecords : List RadiusQuery → Tape → Tape
  | [],a => false::a
  | q::qs,a => radiusRecord q (radiusRecords qs a)

def radiusWork (d : ℕ) (qs : List RadiusQuery) :=
  (qs.map fun q => subtractCost d (radiusWidth q)).sum

theorem radius_batch (qs : List RadiusQuery) (d : ℕ) (a t z v : Tape) :
    Stops subTable (.next,radiusRecords qs a,unary d ++ false::t,z,v)
      (.done,a,t,z,(qs.map fun q => radiusRaw q d).reverse ++ v) (radiusWork d qs+(d+2)) := by
  induction qs generalizing v with
  | nil =>
    have clear (k : ℕ) : drive subTable (k+1) (.erase,a,unary k ++ false::t,z,v) =
        some (.done,a,t,z,v) := by
      induction k with
      | zero => rfl
      | succ k ih => exact ih
    rw [show radiusWork d [] = 0 from rfl,zero_add]
    exact ⟨clear d,rfl⟩
  | cons q qs ih =>
    rw [show radiusWork d (q::qs) = subtractCost d (radiusWidth q) + radiusWork d qs from rfl,
      Nat.add_assoc,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact stops_after (radius_record q d (radiusRecords qs a) t z v) (ih _)

#print axioms radius_columns
#print axioms radius_record
#print axioms radius_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
