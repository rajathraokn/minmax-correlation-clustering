import CorrelationClustering.AstraDeviceReplyRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem reply_back (x a t z v : Tape) :
    drive replyTable (2*x.length+1) (.back,protect x a,t,z,v) =
      some (.restore,a,x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih (b::t)

theorem reply_restore (x a t z v : Tape) :
    drive replyTable (2*x.length+1) (.restore,a,t,protect x z,v) =
      some (.done,x.reverse ++ a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih (b::a)

def replyInput (cs : List (Fin n)) (qs : List RadiusQuery) (Z : ℕ) (t z v : Tape) : Four Tape :=
  let y := false::protect (writtenIds cs [false]).reverse t
  let u := protect (countBlock n Z []).reverse y
  ([false,false],UnitBox.wireRow (qs.map Prod.fst) ++ false::u,
    false::false::false::z,replyThresholds qs (false::v))

def replyWork (qs : List RadiusQuery) :=
  replyTime qs+2+(2*(replyTop qs ++ [false]).length+1+(2*(replyDen qs).length+1))

theorem reply_batch (cs : List (Fin n)) (qs : List RadiusQuery) (Z : ℕ) (t z v : Tape) :
    Stops replyTable (.next,replyInput cs qs Z t z v) (.done,alignInput cs qs Z t z v)
      (replyWork qs) := by
  let y := false::protect (writtenIds cs [false]).reverse t
  let u := protect (countBlock n Z []).reverse y
  let x := replyTop qs ++ [false]
  let d := replyDen qs
  let w := false::false::z
  have g := reply_rows qs [false,false] u (false::w) (false::v)
  have ex : true::false::pushChunk (replyTop qs) [false,false] = protect x.reverse [false] := by
    rw [tagged_protect]
    change _ = pushChunk (replyTop qs ++ [false]) [false,false]
    rw [push_chunk]
    rfl
  have ed : pushChunk d (false::w) = protect d.reverse w := (tagged_protect _ _).symm
  rw [ex,ed] at g
  have h := reply_back x.reverse [false] u (protect d.reverse w) (false::v)
  have j := reply_restore d.reverse [false] (alignTops qs u) w (false::v)
  rw [List.reverse_reverse,List.length_reverse,show x ++ u = _ from (reply_layout qs u).1] at h
  rw [List.reverse_reverse,List.length_reverse,show d ++ [false] = _ from (reply_layout qs u).2] at j
  exact ⟨(drive_join _ g _).trans ((drive_join _ h _).trans j),rfl⟩

#print axioms reply_back
#print axioms reply_restore
#print axioms reply_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
