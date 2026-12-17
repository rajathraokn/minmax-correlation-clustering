import CorrelationClustering.AstraDeviceAlignScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem align_push (w x k : ℕ) (h : x < 2^w) (z : Tape) :
    pushChunk (tagged (List.replicate k false)) (pushChunk (tagged (Bits.field w x)) z) =
      pushChunk (tagged (Bits.field (w+k) x)) z := by
  rw [← push_chunk,align_pad _ _ _ h]
  simp only [tagged,List.flatMap_append]

def alignDen (q : RadiusQuery) := Bits.field q.1.den.size q.1.den

def alignTop (q : RadiusQuery) (t : Tape) :=
  let u := q.1.num.natAbs
  let k := q.2.natAbs
  true::radiusSign q::decide (q.1.num < 0)::
    protect (Bits.field u.size u) (protect (Bits.field k.size k).reverse t)

def alignWord (q : RadiusQuery) := true::protect (Bits.field (radiusWidth q) q.1.den) []
def alignFee (q : RadiusQuery) := 4*radiusWidth q+3*q.2.natAbs.size+9

theorem align_record (q : RadiusQuery) (a t z v : Tape) :
    drive alignTable (alignFee q) (.next,protect (alignDen q) a,alignTop q t,z,v) =
      some (.next,a,t,pushChunk (alignWord q) z,factorHead q v) := by
  let x := q.1.num.natAbs
  let y := q.1.den
  let k := q.2.natAbs
  let w := digits q.1
  let r := Bits.field k.size k
  let b := decide (q.1.num < 0)::radiusSign q::v
  let c := true::true::z
  let u := pushChunk (tagged (Bits.field w y)) c
  let f := pushChunk (Bits.field w x) (false::b)
  have hx : x < 2^w := Nat.size_le.mp (le_max_left _ _)
  have hy : y < 2^w := Nat.size_le.mp (le_max_right _ _)
  have g := align_zip w x.size y.size x y rfl (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)
    a (protect r.reverse t) c (false::b)
  have h := align_extend r.reverse (false::a) t u f
  have len : r.reverse.length = k.size := (List.length_reverse).trans (field_length _ _)
  have ez : true::false::pushChunk (tagged (List.replicate k.size false)) u =
      pushChunk (alignWord q) z := by
    unfold u
    rw [align_push w y k.size hy]
    unfold alignWord
    rw [tagged_protect]
    change _ = pushChunk ([true] ++ (tagged (Bits.field (w+k.size) y) ++ [false])) z
    rw [push_chunk,push_chunk]
    rfl
  have ev : pushChunk (List.replicate k.size false) f = protect (signMag q).reverse b := by
    unfold f
    rw [← push_chunk,← align_pad w x k.size hx,tagged_protect]
    rfl
  have er : pushChunk r.reverse (false::a) = protect r a := by
    rw [pushChunk,List.reverse_reverse,tagged_protect]
  dsimp only at h
  rw [len,ez,ev,er] at h
  have j := align_turn r a t (pushChunk (alignWord q) z) (false::protect (signMag q).reverse b)
  rw [show r.length = k.size from field_length _ _] at j
  rw [show alignFee q = (4*w+2+(4*k.size+2+(3*k.size+1)))+4 by
    change 4*(w+k.size)+3*k.size+9 = _; omega]
  exact (drive_join _ g _).trans ((drive_join _ h _).trans j)

def alignDens : List RadiusQuery → Tape
  | [] => [false]
  | q::qs => protect (alignDen q) (alignDens qs)

def alignTops : List RadiusQuery → Tape → Tape
  | [],t => false::t
  | q::qs,t => alignTop q (alignTops qs t)

def alignBody (qs : List RadiusQuery) := qs.flatMap alignWord
def alignTime (qs : List RadiusQuery) := (qs.map alignFee).sum

theorem align_rows (qs : List RadiusQuery) (t z v : Tape) :
    drive alignTable (alignTime qs+1) (.next,alignDens qs,alignTops qs t,z,v) =
      some (.restore,[false],t,pushChunk (alignBody qs) z,factorHeads qs v) := by
  induction qs generalizing z v with
  | nil => rfl
  | cons q qs ih =>
    rw [show alignTime (q::qs) = alignFee q+alignTime qs from rfl,add_assoc,
      alignDens,alignTops,drive_join _ (align_record _ _ _ _ _),factorHeads,
      show alignBody (q::qs) = alignWord q ++ alignBody qs from rfl,push_chunk]
    exact ih _ _

#print axioms align_push
#print axioms align_record
#print axioms align_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
