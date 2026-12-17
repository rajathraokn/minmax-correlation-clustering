import CorrelationClustering.AstraDeviceFillScales

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive TokenPC where
  | job | field | payload | finish
  deriving Fintype

def nextToken : TokenPC → Bool → TokenPC
  | .job,b => if b then .field else .finish
  | .field,b => if b then .payload else .job
  | .payload,_ => .field
  | .finish,_ => .finish

inductive WrapFeedPC where
  | start | scan (s : TokenPC) | mark (s : TokenPC) (b : Bool)
  | bit (s : TokenPC) (b : Bool) | last (s : TokenPC) | endMark | done
  deriving Fintype

def wrapFeed : Table WrapFeedPC
  | .start,_ => some (.scan .job,.stay,.stay,.push false,.stay)
  | .scan .finish,_ => some (.endMark,.stay,.stay,.push false,.stay)
  | .scan s,(_,_,_,some b) => some (.mark (nextToken s b) b,.stay,.stay,.push true,.pop)
  | .mark s b,_ => some (.bit s b,.stay,.stay,.push true,.stay)
  | .bit s b,_ => some (.last s,.stay,.stay,.push b,.stay)
  | .last s,_ => some (.scan s,.stay,.stay,.push true,.stay)
  | .endMark,_ => some (.done,.stay,.stay,.push true,.stay)
  | _,_ => none

def wrapBits (x y : Tape) := (tagged x).reverse ++ y

theorem wrap_append (x y r : Tape) :
    wrapBits (x++y) r = wrapBits y (wrapBits x r) := by
  simp [wrapBits,tagged,List.flatMap_append,List.reverse_append]

theorem wrap_field (x y a t z v : Tape) :
    drive wrapFeed (4*(protect x []).length) (.scan .field,a,t,protect y z,protect x v) =
      some (.scan .job,a,t,protect (wrapBits (protect x []) y) z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    change drive wrapFeed (4*(true::b::protect x []).length) _ =
      some (.scan .job,a,t,protect (wrapBits ([true,b]++protect x []) y) z,v)
    rw [wrap_append,List.length_cons,List.length_cons,
      show 4*((protect x []).length+1+1) = 4*(protect x []).length+1+1+1+1+1+1+1+1 by omega]
    exact ih (b::true::true::true::y)

theorem wrap_jobs (ds : List (Finset (Fin n))) (w y a t z v : Tape) :
    drive wrapFeed (4*(scaleStream ds w []).length)
        (.scan .job,a,t,protect y z,scaleStream ds w v) =
      some (.scan .finish,a,t,protect (wrapBits (scaleStream ds w []) y) z,v) := by
  induction ds generalizing y with
  | nil => rfl
  | cons U ds ih =>
    let x := protect (packedMask U) w
    have e : scaleStream (U::ds) w [] = [true] ++ (protect x [] ++ scaleStream ds w []) := by
      change true::protect x (scaleStream ds w []) = _
      simp [protect]
    rw [e,wrap_append,wrap_append,List.length_append,List.length_append,
      show 4*([true].length+((protect x []).length+(scaleStream ds w []).length)) =
        4*(protect x []).length+4*(scaleStream ds w []).length+1+1+1+1 by simp; omega]
    change drive wrapFeed (4*(protect x []).length+4*(scaleStream ds w []).length)
        (.scan .field,a,t,protect (true::true::y) z,protect x (scaleStream ds w v)) = _
    rw [drive_join _ (wrap_field x _ _ _ _ _)]
    exact ih _

theorem wrap_feed (ds : List (Finset (Fin n))) (w a t z v : Tape) :
    let feed := scaleStream ds w []
    Stops wrapFeed (.start,a,t,z,scaleStream ds w v)
      (.done,a,t,protect (protect feed []).reverse z,v) (4*feed.length+3) := by
  intro feed
  have h := wrap_jobs ds w [] a t z v
  have e : (protect feed []).reverse = false::wrapBits feed [] := by
    rw [tagged_protect,List.reverse_append]
    simp [wrapBits]
  refine ⟨?_,rfl⟩
  rw [e,drive]
  change drive wrapFeed (4*feed.length+2) (.scan .job,a,t,protect [] z,scaleStream ds w v) = _
  unfold feed
  rw [drive_join _ h]
  cases v <;> rfl

#print axioms wrap_append
#print axioms wrap_field
#print axioms wrap_jobs
#print axioms wrap_feed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
