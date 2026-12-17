import CorrelationClustering.AstraDeviceFactorDigits

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def factorHead (q : RadiusQuery) (v : Tape) :=
  let k := q.2.natAbs
  true::pushChunk (Bits.field k.size k)
    (false::protect (signMag q).reverse (decide (q.1.num < 0)::radiusSign q::v))

def factorFee (q : RadiusQuery) :=
  let k := q.2.natAbs
  digitTime k.size k+k.size+3*radiusWidth q+6

theorem factor_head (q : RadiusQuery) (a t z v : Tape) :
    drive factorTable (factorFee q) (.start,a,t,z,factorHead q v) =
      some (.start,signHead q a,t,z,v) := by
  let k := q.2.natAbs
  let x := signMag q
  let u := unary k ++ false::a
  let y := decide (q.1.num < 0)::radiusSign q::v
  have g := factor_digits k.size k (Nat.size_le.mp le_rfl) a t z
    (false::protect x.reverse y)
  have h := factor_copy x.reverse (false::u) t z y
  rw [List.length_reverse,show x.length = radiusWidth q from field_length _ _,
    show pushChunk x.reverse (false::u) = protect x u by
      rw [pushChunk,List.reverse_reverse,tagged_protect]] at h
  have c : drive factorTable (3*radiusWidth q+1+3)
      (.copy,false::u,t,z,protect x.reverse y) = some (.start,signHead q a,t,z,v) := by
    rw [drive_join _ h]
    rfl
  rw [show factorFee q = (digitTime k.size k+k.size+(3*radiusWidth q+1+3+1))+1 by
    change digitTime k.size k+k.size+3*radiusWidth q+6 = _; omega]
  exact (drive_join _ g _).trans c

def factorHeads : List RadiusQuery → Tape → Tape
  | [],v => v
  | q::qs,v => factorHeads qs (factorHead q v)

def factorTime (qs : List RadiusQuery) := (qs.map factorFee).sum

theorem factor_heads (qs : List RadiusQuery) (a t z v : Tape) :
    drive factorTable (factorTime qs) (.start,false::a,t,z,factorHeads qs v) =
      some (.start,signHeads qs a,t,z,v) := by
  induction qs generalizing a v with
  | nil => rfl
  | cons q qs ih =>
    rw [show factorTime (q::qs) = factorFee q+factorTime qs from rfl,add_comm]
    exact (drive_join _ (ih a (factorHead q v)) _).trans (factor_head q (signHeads qs a) t z v)

#print axioms factor_head
#print axioms factor_heads
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
