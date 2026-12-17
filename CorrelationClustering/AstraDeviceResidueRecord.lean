import CorrelationClustering.AstraDeviceResidueDecode

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def productTail (q : RadiusQuery) (t : Tape) :=
  radiusSign q :: (Bits.field (radiusWidth q) q.1.num.natAbs ++ radiusFree q::t)

theorem limit_decode (q : RadiusQuery) (a t z v : Tape) :
    let k := q.2.natAbs
    let ys := repeatBorrow (radiusBase q) k
    Stops decodeLimit (.start,columnTape ys a,false::productTail q t,z,unary k ++ false::v)
      (.done,radiusRecord q a,t,z,v) (8*radiusWidth q+k+6) := by
  intro k ys
  have l : ys.length = radiusWidth q := (repeat_width _ _).1.trans (radius_base q).1
  let u := Bits.field (radiusWidth q) q.1.num.natAbs
  let s := unary k ++ false::v
  have g := limit_read ys u ((field_length _ _).trans l.symm) (!radiusSign q)
    a (radiusFree q::t) (false::z) s
  rw [l,residue_limit] at g
  have h := limit_back (radiusColumns q) a (radiusFree q::t) (false::z) s
  rw [(radius_columns q).1] at h
  have r := limit_clear k (radiusFree q) (columnTape (radiusColumns q) a) t z v
  refine ⟨?_,rfl⟩
  rw [show 8*radiusWidth q+k+6 =
    4*radiusWidth q+1+(4*radiusWidth q+(k+2+1))+1+1 by omega]
  exact (drive_join decodeLimit g _).trans ((drive_join decodeLimit h _).trans r)

def buildLimit := seqTable productTable decodeLimit (fun _ => .start)

def productInput (q : RadiusQuery) (a t z v : Tape) : Four Tape :=
  (columnTape (radiusBase q) a,unary q.2.natAbs ++ false::productTail q t,z,false::v)

def productTime (q : RadiusQuery) :=
  q.2.natAbs*(8*radiusWidth q+3)+1+(8*radiusWidth q+q.2.natAbs+6)

/-- Produce a signed comparison record without a supplied denominator product. -/
theorem build_limit (q : RadiusQuery) (a t z v : Tape) :
    Stops buildLimit (.inl (.loop (false,false)),productInput q a t z v)
      (.inr .done,radiusRecord q a,t,z,v) (productTime q) := by
  have g := product_run (radiusBase q) q.2.natAbs a (productTail q t) z (false::v)
  rw [(radius_base q).1] at g
  exact seq_stops (q := decodeLimit) (fun _ => .start) g (limit_decode q a t z v)

theorem product_rate (q : RadiusQuery) (H : ℕ) (h : 1 ≤ H)
    (hj : q.2.natAbs ≤ H) (hw : radiusWidth q ≤ 2*H) :
    productTime q ≤ 44*H^2 := by
  apply le_trans (b := H*(8*(2*H)+3)+1+(8*(2*H)+H+6))
  · unfold productTime
    gcongr
  nlinarith

#print axioms limit_decode
#print axioms build_limit
#print axioms product_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
