import CorrelationClustering.AstraDeviceParentRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive Inbox where
  | one | two | three
  deriving Fintype

inductive UnrollPC where
  | beginLoad | scan (i : Inbox) | bit (i : Inbox) | tag (i : Inbox) | done
  deriving Fintype

def Inbox.push (i : Inbox) (b : Bool) (x : Edit) : Four Edit :=
  match i with
  | .one => (.push b,.stay,.stay,x)
  | .two => (.stay,.push b,.stay,x)
  | .three => (.stay,.stay,.push b,x)

def unrollJob : Table UnrollPC
  | .beginLoad,_ => some (.scan .one,Inbox.one.push false .pop)
  | .scan i,(_,_,_,some true) => some (.bit i,.stay,.stay,.stay,.pop)
  | .bit i,(_,_,_,some b) => some (.tag i,i.push b .pop)
  | .tag i,_ => some (.scan i,i.push true .stay)
  | .scan .one,(_,_,_,some false) => some (.scan .two,Inbox.two.push false .pop)
  | .scan .two,(_,_,_,some false) => some (.scan .three,Inbox.three.push false .pop)
  | .scan .three,(_,_,_,some false) => some (.done,.stay,.stay,.stay,.pop)
  | _,_ => none

def Inbox.state (i : Inbox) (x a t z v : Tape) : Four Tape :=
  match i with
  | .one => (protect x a,t,z,v)
  | .two => (a,protect x t,z,v)
  | .three => (a,t,protect x z,v)

theorem unroll_scan (i : Inbox) (x y a t z v : Tape) :
    drive unrollJob (3*x.length) (.scan i,i.state y a t z (protect x v)) =
      some (.scan i,i.state (x.reverse ++ y) a t z (false::v)) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1) = 3*x.length+1+1+1 by omega]
    cases i <;> exact ih (b::y)

def jobTape (d : Four Tape) :=
  protect d.1.reverse (protect d.2.1.reverse (protect d.2.2.1.reverse (protect d.2.2.2 [])))

def unrollTime (d : Four Tape) := 3*(d.1.length+d.2.1.length+d.2.2.1.length)+4

theorem unroll_job (d : Four Tape) (a t z : Tape) :
    Stops unrollJob (.beginLoad,a,t,z,false::jobTape d)
      (.done,zip4 protect d (a,t,z,[])) (unrollTime d) := by
  obtain ⟨x,y,u,v⟩ := d
  let V := protect v []
  let U := protect u.reverse V
  have h := unroll_scan .one x.reverse [] a t z (protect y.reverse U)
  have g := unroll_scan .two y.reverse [] (protect x a) t z U
  have r := unroll_scan .three u.reverse [] (protect x a) (protect y t) z V
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,Inbox.state] at h g r
  have e : unrollTime (x,y,u,v) =
      (3*x.length+((3*y.length+((3*u.length+1)+1))+1))+1 := by simp only [unrollTime]; omega
  rw [e]
  exact ⟨(drive_join unrollJob h ((3*y.length+((3*u.length+1)+1))+1)).trans ((drive_join unrollJob g ((3*u.length+1)+1)).trans
    ((drive_join unrollJob r 1).trans rfl)),rfl⟩

#print axioms unroll_scan
#print axioms unroll_job
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
