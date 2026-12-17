import CorrelationClustering.AstraDeviceMatrixStream

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def peelFeed : Table WrapFeedPC
  | .scan .job,(_,_,_,some true) => some (.scan .field,.stay,.stay,.stay,.pop)
  | .scan .job,(_,_,_,some false) => some (.endMark,.stay,.stay,.push false,.pop)
  | .scan s,(_,_,_,some b) => some (.mark (nextToken s b) b,.stay,.stay,.push true,.pop)
  | .mark s b,_ => some (.bit s b,.stay,.stay,.push true,.stay)
  | .bit s b,_ => some (.last s,.stay,.stay,.push b,.stay)
  | .last s,_ => some (.scan s,.stay,.stay,.push true,.stay)
  | .endMark,_ => some (.done,.stay,.stay,.push true,.stay)
  | _,_ => none

theorem peel_field (x y a t z v : Tape) :
    drive peelFeed (4*(protect x []).length) (.scan .field,a,t,protect y z,protect x v) =
      some (.scan .job,a,t,protect (wrapBits (protect x []) y) z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    change drive peelFeed (4*(true::b::protect x []).length) _ =
      some (.scan .job,a,t,protect (wrapBits ([true,b]++protect x []) y) z,v)
    rw [wrap_append,List.length_cons,List.length_cons,
      show 4*((protect x []).length+1+1) = 4*(protect x []).length+1+1+1+1+1+1+1+1 by omega]
    exact ih (b::true::true::true::y)

theorem peel_jobs (xs : List Tape) (M y a t z v : Tape) :
    drive peelFeed (4*(matrixRows xs M).length+xs.length+2)
        (.scan .job,a,t,protect y z,matrixFeed xs M v) =
      some (.done,a,t,protect (false::wrapBits (matrixRows xs M) y) z,v) := by
  induction xs generalizing y with
  | nil => rfl
  | cons x xs ih =>
    let d := protect x M
    have e : matrixRows (x::xs) M = protect d [] ++ matrixRows xs M := by
      change protect d (matrixRows xs M) = _
      simp [protect]
    rw [e,wrap_append,List.length_append,List.length_cons,
      show 4*((protect d []).length+(matrixRows xs M).length)+(xs.length+1)+2 =
        4*(protect d []).length+(4*(matrixRows xs M).length+xs.length+2)+1 by omega]
    change drive peelFeed (4*(protect d []).length+(4*(matrixRows xs M).length+xs.length+2))
        (.scan .field,a,t,protect y z,protect d (matrixFeed xs M v)) = _
    rw [drive_join _ (peel_field d _ _ _ _ _)]
    exact ih _

theorem peel_reverse (x y : Tape) :
    false::wrapBits x y = (protect x []).reverse ++ y := by
  rw [tagged_protect,List.reverse_append]
  simp [wrapBits]

def peelPass : Table WrapFeedPC
  | .scan .field,(_,_,_,some true) => some (.mark .payload true,.stay,.stay,.push true,.pop)
  | .mark .payload _,_ => some (.scan .payload,.stay,.stay,.push true,.stay)
  | .scan .payload,(_,_,_,some b) => some (.last .field,.stay,.stay,.push b,.pop)
  | .last .field,_ => some (.scan .field,.stay,.stay,.push true,.stay)
  | .scan .field,(_,_,_,some false) => some (.endMark,.stay,.stay,.push false,.pop)
  | .endMark,_ => some (.done,.stay,.stay,.push true,.stay)
  | _,_ => none

theorem peel_pass (x y a t z v : Tape) :
    Stops peelPass (.scan .field,a,t,protect y z,protect x v)
      (.done,a,t,protect ((protect x []).reverse ++ y) z,v) (4*x.length+2) := by
  induction x generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [show protect (b::x) [] = [true,b] ++ protect x [] from rfl,
      List.reverse_append,List.append_assoc,List.length_cons,
      show 4*(x.length+1)+2 = 4*x.length+2+1+1+1+1 by omega]
    exact ih (b::true::y)

def peelBoth := seqTable peelFeed peelPass (fun _ => .scan .field)

theorem peel_both (xs : List Tape) (M p a t z v : Tape) :
    let ds := matrixRows xs M
    let y := (protect p []).reverse ++ (protect ds []).reverse
    Stops peelBoth (.inl (.scan .job),a,t,protect [] z,matrixFeed xs M (protect p v))
      (.inr .done,a,t,protect y z,v)
      (4*ds.length+xs.length+2+1+(4*p.length+2)) := by
  intro ds y
  have h := peel_jobs xs M [] a t z (protect p v)
  rw [peel_reverse,List.append_nil] at h
  exact seq_stops (p := peelFeed) (q := peelPass) (fun _ => .scan .field) ⟨h,rfl⟩
    (peel_pass p (protect ds []).reverse a t z v)

#print axioms peel_field
#print axioms peel_jobs
#print axioms peel_reverse
#print axioms peel_pass
#print axioms peel_both
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
