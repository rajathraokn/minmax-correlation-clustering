import CorrelationClustering.AstraDeviceReplyScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def replyThreshold (q : RadiusQuery) (v : Tape) :=
  radiusSign q :: protect q.2.natAbs.bits.reverse v

def replyFee (q : RadiusQuery) :=
  5*q.1.num.natAbs.size+4*q.1.den.size+4*q.2.natAbs.size+16

theorem reply_head (q : RadiusQuery) (a t z v : Tape) :
    drive replyTable (replyFee q) (.next,a,true::UnitBox.wirePair (UnitBox.wireRat q.1) t,
      z,replyThreshold q v) =
      some (.next,pushChunk (alignTop q []) a,t,pushChunk (protect (alignDen q) []) z,v) := by
  let b := decide (q.1.num < 0)
  let x := q.1.num.natAbs.bits
  let y := q.1.den.bits
  let r := q.2.natAbs.bits.reverse
  let c := pushChunk [true,radiusSign q,b] a
  let u := pushChunk (protect x []) c
  let f := pushChunk (protect y []) z
  have g := reply_num x y c t z (protect r v)
  have h := reply_den y u t z (protect r v)
  have j := reply_mag r u t f v
  have e : pushChunk (alignTop q []) a = pushChunk (protect r []) u := by
    simp only [alignTop,reply_bits]
    have ap : protect x (protect r []) = protect x [] ++ protect r [] := by
      simp only [tagged_protect,List.append_assoc,List.cons_append,List.nil_append]
    change pushChunk ([true,radiusSign q,b] ++ protect x (protect r [])) a = _
    rw [ap,push_chunk,push_chunk]
  have time : replyFee q = (5*x.length+3+(4*y.length+2+(4*r.length+2)))+9 := by
    simp only [x,y,r,List.length_reverse,Nat.size_eq_bits_len,replyFee]
    omega
  rw [time,e,alignDen,reply_bits,UnitBox.wireRat,reply_pair,reply_pair]
  exact (drive_join _ g _).trans ((drive_join _ h _).trans j)

def replyThresholds : List RadiusQuery → Tape → Tape
  | [],v => v
  | q::qs,v => replyThreshold q (replyThresholds qs v)

def replyTime (qs : List RadiusQuery) := (qs.map replyFee).sum
def replyTop (qs : List RadiusQuery) := qs.flatMap fun q => alignTop q []
def replyDen (qs : List RadiusQuery) := qs.flatMap fun q => protect (alignDen q) []

theorem reply_rows (qs : List RadiusQuery) (a t z v : Tape) :
    drive replyTable (replyTime qs+2)
      (.next,a,UnitBox.wireRow (qs.map Prod.fst) ++ false::t,z,replyThresholds qs v) =
      some (.back,true::false::pushChunk (replyTop qs) a,t,pushChunk (replyDen qs) z,v) := by
  induction qs generalizing a z with
  | nil => rfl
  | cons q qs ih =>
    have ap (x y : Tape) : UnitBox.wirePair x y ++ false::t = UnitBox.wirePair x (y ++ false::t) :=
      List.append_assoc _ _ _
    rw [show replyTime (q::qs) = replyFee q+replyTime qs from rfl,add_assoc,
      List.map_cons,UnitBox.wireRow,List.cons_append,ap,replyThresholds,
      drive_join _ (reply_head q _ _ _ _),
      show replyTop (q::qs) = alignTop q [] ++ replyTop qs from rfl,
      show replyDen (q::qs) = protect (alignDen q) [] ++ replyDen qs from rfl,
      push_chunk,push_chunk]
    exact ih _ _

theorem reply_layout (qs : List RadiusQuery) (t : Tape) :
    (replyTop qs ++ [false]) ++ t = alignTops qs t ∧
    replyDen qs ++ [false] = alignDens qs := by
  induction qs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih =>
    rw [show replyTop (q::qs) = alignTop q [] ++ replyTop qs from rfl,
      show replyDen (q::qs) = protect (alignDen q) [] ++ replyDen qs from rfl,
      List.append_assoc (alignTop q []),List.append_assoc (alignTop q []),ih.1,List.append_assoc,ih.2,alignTops,alignDens]
    simp only [alignTop,tagged_protect,List.append_assoc,List.cons_append,List.nil_append,
      true_and]

#print axioms reply_head
#print axioms reply_rows
#print axioms reply_layout
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
