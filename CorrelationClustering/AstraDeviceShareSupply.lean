import CorrelationClustering.AstraDeviceDepthScaled

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive SharePC where
  | start | scan (copy : Bool) | bit (copy : Bool) | tag (copy : Bool)
  | restore | fetch | mark | done
  deriving Fintype

def sourceEdit (first : Bool) (x z v : Edit) : Four Edit :=
  if first then (x,.stay,z,v) else (.stay,x,z,v)

def sourceState (first : Bool) (x y z v : Tape) : Four Tape :=
  if first then (x,y,z,v) else (y,x,z,v)

def shareTop (first : Bool) : Table SharePC := fun q h =>
  let t := if first then h.1 else h.2.1
  let act := sourceEdit first
  match q,t,h.2.2.1 with
  | .start,_,_ =>
    let c := h.2.2.2.isSome
    some (.scan c,act .stay (.push false) (if c then .push false else .stay))
  | .scan c,some true,_ => some (.bit c,act .pop .stay .stay)
  | .bit c,some b,_ => some (.tag c,act .pop (.push b) (if c then .push b else .stay))
  | .tag c,_,_ => some (.scan c,act .stay (.push true) (if c then .push true else .stay))
  | .scan _,some false,_ => some (.restore,act .stay .stay .stay)
  | .restore,_,some true => some (.fetch,act .stay .pop .stay)
  | .fetch,_,some b => some (.mark,act (.push b) .pop .stay)
  | .mark,_,_ => some (.restore,act (.push true) .stay .stay)
  | .restore,_,some false => some (.done,act .stay .pop .stay)
  | _,_,_ => none

def conditionalFrame (c : Bool) (x v : Tape) := if c then protect x v else v

theorem share_scan (f c : Bool) (x r a y z v : Tape) :
    drive (shareTop f) (3*x.length)
      (.scan c,sourceState f (protect x a) y (protect r z) (conditionalFrame c r v)) =
    some (.scan c,sourceState f (false::a) y (protect (x.reverse ++ r) z)
      (conditionalFrame c (x.reverse ++ r) v)) := by
  induction x generalizing r with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1) = 3*x.length+1+1+1 by omega]
    cases f <;> cases c <;> exact ih (b::r)

theorem share_restore (f : Bool) (x r a y z v : Tape) :
    drive (shareTop f) (3*x.length+1)
      (.restore,sourceState f (protect r a) y (protect x z) v) =
    some (.done,sourceState f (protect (x.reverse ++ r) a) y z v) := by
  induction x generalizing r with
  | nil => cases f <;> rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    cases f <;> exact ih (b::r)

def extendJob (x v : Tape) := conditionalFrame v.head?.isSome x.reverse v

theorem share_top (f : Bool) (x a y z v : Tape) :
    Stops (shareTop f) (.start,sourceState f (protect x a) y z v)
      (.done,sourceState f (protect x a) y z (extendJob x v)) (6*x.length+3) := by
  let c := v.head?.isSome
  have h := share_scan f c x [] a y z v
  rw [List.append_nil] at h
  have g := share_restore f x.reverse [] a y z (extendJob x v)
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at g
  have start : drive (shareTop f) 1 (.start,sourceState f (protect x a) y z v) =
      some (.scan c,sourceState f (protect x a) y (protect [] z) (conditionalFrame c [] v)) := by
    unfold c
    cases f <;> cases v <;> rfl
  refine ⟨?_,by cases f <;> rfl⟩
  rw [show 6*x.length+3 = 1+(3*x.length+(3*x.length+1+1)) by omega,
    drive_join _ start,drive_join _ h]
  cases f <;> exact g

inductive SupplyPC where
  | start | scan (i : Inbox) | bit (i : Inbox) | tag (i : Inbox) | done
  deriving Fintype

def feedEdit (i : Inbox) (b : Bool) (x : Edit) : Four Edit :=
  match i with
  | .one => (.push b,.stay,x,.stay)
  | .two => (.stay,.push b,x,.stay)
  | .three => (.stay,.stay,x,.push b)

def supply : Table SupplyPC
  | .start,_ => some (.scan .one,.stay,.stay,.stay,.stay)
  | .scan i,(_,_,some true,_) => some (.bit i,.stay,.stay,.pop,.stay)
  | .bit i,(_,_,some b,_) => some (.tag i,feedEdit i b .pop)
  | .tag i,_ => some (.scan i,feedEdit i true .stay)
  | .scan .one,(_,_,some false,_) => some (.scan .two,.stay,.stay,.pop,.stay)
  | .scan .two,(_,_,some false,_) => some (.scan .three,.stay,.stay,.pop,.push false)
  | .scan .three,(_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | _,_ => none

def feedState (i : Inbox) (x a t z v : Tape) : Four Tape :=
  match i with
  | .one => (protect x a,t,z,v)
  | .two => (a,protect x t,z,v)
  | .three => (a,t,z,protect x v)

theorem supply_scan (i : Inbox) (x y a t z v : Tape) :
    drive supply (3*x.length) (.scan i,feedState i y a t (protect x z) v) =
      some (.scan i,feedState i (x.reverse ++ y) a t (false::z) v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1) = 3*x.length+1+1+1 by omega]
    cases i <;> exact ih (b::y)

def supplyTape (a b c d : Tape) :=
  protect a.reverse (protect b.reverse (protect d.reverse c))

theorem supply_run (x y a b c d v : Tape) :
    Stops supply (.start,protect x [],protect y [],supplyTape a b c d,v)
      (.done,protect (a++x) [],protect (b++y) [],c,protect d v)
      (3*(a.length+b.length+d.length)+4) := by
  have h := supply_scan .one a.reverse x [] (protect y []) (protect b.reverse (protect d.reverse c)) v
  have g := supply_scan .two b.reverse y (protect (a++x) []) [] (protect d.reverse c) v
  have r := supply_scan .three d.reverse [] (protect (a++x) []) (protect (b++y) []) c v
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,feedState] at h g r
  refine ⟨?_,rfl⟩
  rw [show 3*(a.length+b.length+d.length)+4 =
    (3*a.length+((3*b.length+((3*d.length+1)+1))+1))+1 by omega,drive]
  change drive supply _ (.scan .one,protect x [],protect y [],supplyTape a b c d,v) = _
  unfold supplyTape
  rw [drive_join _ h,drive]
  change drive supply _ (.scan .two,protect (a++x) [],protect y [],protect b.reverse (protect d.reverse c),v) = _
  rw [drive_join _ g,drive]
  change drive supply _ (.scan .three,protect (a++x) [],protect (b++y) [],protect d.reverse c,protect [] v) = _
  rw [drive_join _ r]
  rfl

def shareSupply := seqTable (shareTop false)
  (seqTable (shareTop true) supply (fun _ => .start)) (fun _ => .inl .start)

def onceTapes (x y a b c d v : Tape) : Four Tape :=
  (protect x [],protect y [],supplyTape a b (protect c []) d,v)

def supplyTime (x y a b d : Tape) := 6*(x.length+y.length)+3*(a.length+b.length+d.length)+12

theorem share_supply (x y a b c d v : Tape) :
    Stops shareSupply (.inl .start,onceTapes x y a b c d v)
      (.inr (.inr .done),sealTapes (a++x,b++y,c,d) (extendJob x (extendJob y v)))
      (supplyTime x y a b d) := by
  let z := supplyTape a b (protect c []) d
  have h := share_top false y [] (protect x []) z v
  have g := share_top true x [] (protect y []) z (extendJob y v)
  have r := supply_run x y a b (protect c []) d (extendJob x (extendJob y v))
  rw [show supplyTime x y a b d = 6*y.length+3+1+
    (6*x.length+3+1+(3*(a.length+b.length+d.length)+4)) by unfold supplyTime; omega]
  exact seq_stops (q := seqTable (shareTop true) supply (fun _ => .start))
    (fun _ => .inl .start) h (seq_stops (q := supply) (fun _ => .start) g r)

theorem supply_time (x y a b c d v : Tape) :
    supplyTime x y a b d ≤ 3*tapeSize ((),sealTapes (a++x,b++y,c,d) v) := by
  simp only [supplyTime,tapeSize,sealTapes,zip4,protect_length,List.length_append,List.length_nil]
  omega

#print axioms share_scan
#print axioms share_restore
#print axioms share_top
#print axioms supply_scan
#print axioms supply_run
#print axioms share_supply
#print axioms supply_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
