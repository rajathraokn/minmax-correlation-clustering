import CorrelationClustering.AstraDeviceSignScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def signHead (q : RadiusQuery) (a : Tape) :=
  true::radiusSign q::decide (q.1.num < 0)::
    protect (signMag q) (unary q.2.natAbs ++ false::a)

def signFee (q : RadiusQuery) := 5*radiusWidth q+q.2.natAbs+7

theorem sign_control (q : RadiusQuery) (a t z v : Tape) :
    drive stageSign (signFee q) (.next,signHead q a,t,z,v) =
      some (.next,a,true::limitControl q t,true::radiusSign q::z,v) := by
  let s := radiusSign q
  let b := decide (q.1.num < 0)
  let x := signMag q
  let k := q.2.natAbs
  let u := unary k ++ false::a
  let y := true::s::z
  have g := sign_scan x s b false u t y (false::v)
  rw [Bool.false_or,show signFree s b (decide (0 < residueValue x)) = radiusFree q from sign_free q,
    show pushChunk x (false::v) = protect x.reverse v from (tagged_protect _ _).symm] at g
  have h := sign_back x.reverse s u (radiusFree q::t) y v
  rw [List.reverse_reverse,List.length_reverse] at h
  have r := sign_units k a (false::s::(x ++ radiusFree q::t)) y v
  have len : x.length = radiusWidth q := field_length _ _
  rw [show signFee q = (3*x.length+1+(2*x.length+2+(k+1)))+3 by
    unfold signFee; rw [len]; unfold k; omega]
  exact (drive_join stageSign g _).trans ((drive_join stageSign h _).trans r)

def signHeads : List RadiusQuery → Tape → Tape
  | [],a => false::a
  | q::qs,a => signHead q (signHeads qs a)

def signTime (qs : List RadiusQuery) := (qs.map signFee).sum

theorem sign_controls (qs : List RadiusQuery) (a t z v : Tape) :
    drive stageSign (signTime qs+1) (.next,signHeads qs a,t,z,v) =
      some (.den,a,limitControls qs t,pushChunk (qs.map radiusSign) z,v) := by
  induction qs generalizing t z with
  | nil => rfl
  | cons q qs ih =>
    rw [show signTime (q::qs) = signFee q+signTime qs from rfl,add_assoc,
      signHeads,drive_join _ (sign_control _ _ _ _ _),limitControls,List.map_cons,
      show pushChunk (radiusSign q::qs.map radiusSign) z =
        pushChunk (qs.map radiusSign) (true::radiusSign q::z) from push_chunk [radiusSign q] _ _]
    exact ih _ _

theorem sign_column (w d : ℕ) (a t z v : Tape) :
    drive stageSign (6*w+2) (.more,protect (Bits.field w d) a,t,z,v) =
      some (.den,a,t,pushChunk (columnTape (pairColumns w d 0) []) z,v) := by
  induction w generalizing d z with
  | zero => rfl
  | succ w ih =>
    let b := decide (d%2 = 1)
    let xs := columnTape (pairColumns w (d/2) 0) []
    rw [show columnTape (pairColumns (w+1) d 0) [] = [true,b,false] ++ xs from rfl,
      push_chunk,show 6*(w+1)+2 = 6*w+2+6 by omega]
    exact ih (d/2) (true::false::true::b::true::true::z)

def signDens : List RadiusQuery → Tape
  | [] => [false]
  | q::qs => true::protect (Bits.field (radiusWidth q) q.1.den) (signDens qs)

def denTime (qs : List RadiusQuery) := (qs.map fun q => 6*radiusWidth q+3).sum

theorem sign_feeds (qs : List RadiusQuery) (t z v : Tape) :
    drive stageSign (denTime qs) (.den,signDens qs,t,z,v) =
      some (.den,[false],t,limitFeeds qs z,v) := by
  induction qs generalizing z with
  | nil => rfl
  | cons q qs ih =>
    have g := sign_column (radiusWidth q) q.1.den (signDens qs) t (false::z) v
    rw [show pushChunk (columnTape (pairColumns (radiusWidth q) q.1.den 0) []) (false::z) =
        limitFeed q z from (tagged_protect _ _).symm] at g
    rw [show denTime (q::qs) = (6*radiusWidth q+2+denTime qs)+1 by
      change 6*radiusWidth q+3+denTime qs = _; omega]
    exact (drive_join _ g _).trans (ih _)

#print axioms sign_control
#print axioms sign_controls
#print axioms sign_column
#print axioms sign_feeds
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
