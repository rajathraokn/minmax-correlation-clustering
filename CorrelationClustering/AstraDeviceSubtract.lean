import CorrelationClustering.AstraDeviceRatio

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive SubPC where
  | next | sign | loop (p : Bool × Bool)
  | read (p : Bool × Bool) (c : Bool) | left (p : Bool × Bool) (c : Bool)
  | right (p : Bool × Bool) (c x : Bool) | tag (p : Bool × Bool) (c : Bool)
  | back (p : Bool × Bool) | low (p : Bool × Bool) | high (p : Bool × Bool)
  | mark (p : Bool × Bool) | restore (b : Bool)
  | clear (b : Bool) | skip (b : Bool) | drop (b : Bool) | erase | done
  deriving Fintype

/-- p.1 records a nonpositive numerator. p.2 records positive fuel
and the absence of underflow on all completed subtractions. -/
def subTable : Table SubPC
  | .next, (some true,_,_,_) => some (.sign,.pop,.stay,.stay,.push false)
  | .sign, (some b,some d,_,_) => some (.loop (b,d),.pop,.stay,.stay,.stay)
  | .loop p, (_,some true,_,_) => some (.read p false,.stay,.pop,.push false,.push true)
  | .read p c, (some true,_,_,_) => some (.left p c,.pop,.stay,.stay,.stay)
  | .left p c, (some x,_,_,_) => some (.right p c x,.pop,.stay,.push x,.stay)
  | .right p c x, (some y,_,_,_) =>
      some (.tag p (takeDigit x y c).2,.pop,.stay,.push (takeDigit x y c).1,.stay)
  | .tag p c, _ => some (.read p c,.stay,.stay,.push true,.stay)
  | .read p c, _ => some (.back (p.1,p.2 && !c),.stay,.stay,.stay,.stay)
  | .back p, (_,_,some true,_) => some (.low p,.stay,.stay,.pop,.stay)
  | .low p, (_,_,some d,_) => some (.high p,.push d,.stay,.pop,.stay)
  | .high p, (_,_,some x,_) => some (.mark p,.push x,.stay,.pop,.stay)
  | .mark p, _ => some (.back p,.push true,.stay,.stay,.stay)
  | .back p, _ => some (.loop p,.stay,.stay,.pop,.stay)
  | .loop p, _ => some (.restore (p.1 || p.2),.stay,.stay,.stay,.stay)
  | .restore b, (_,_,_,some true) => some (.restore b,.stay,.push true,.stay,.pop)
  | .restore b, _ => some (.clear b,.stay,.stay,.stay,.pop)
  | .clear b, (some true,_,_,_) => some (.skip b,.pop,.stay,.stay,.stay)
  | .skip b, _ => some (.drop b,.pop,.stay,.stay,.stay)
  | .drop b, _ => some (.clear b,.pop,.stay,.stay,.stay)
  | .clear b, _ => some (.next,.pop,.stay,.stay,.push b)
  | .next, _ => some (.erase,.pop,.stay,.stay,.stay)
  | .erase, (_,some true,_,_) => some (.erase,.stay,.pop,.stay,.stay)
  | .erase, _ => some (.done,.stay,.pop,.stay,.stay)
  | _, _ => none

def columnTape : Columns → Tape → Tape
  | [], t => false::t
  | (x,y)::xs, t => true::x::y::columnTape xs t

def reverseColumns : Columns → Tape → Tape
  | [], z => z
  | (x,y)::xs, z => reverseColumns xs (true::y::x::z)

theorem subtract_read (xs : Columns) (p : Bool × Bool) (c : Bool) (a t z v : Tape) :
    let r := subtractColumns c xs
    drive subTable (4*xs.length+1) (.read p c,columnTape xs a,t,z,v) =
      some (.back (p.1,p.2 && !r.2),false::a,t,reverseColumns r.1 z,v) := by
  induction xs generalizing c z with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨x,y⟩ := b
    rw [List.length_cons,show 4*(xs.length+1)+1 = (4*xs.length+1)+4 by omega]
    exact ih (takeDigit x y c).2 (true::(takeDigit x y c).1::x::z)

#print axioms subtract_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem subtract_back (xs : Columns) (p : Bool × Bool) (a t z v : Tape) :
    drive subTable (4*xs.length) (.back p,false::a,t,reverseColumns xs z,v) =
      some (.back p,columnTape xs a,t,z,v) := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨x,y⟩ := b
    rw [List.length_cons,show 4*(xs.length+1) = 4*xs.length+4 by omega,
      reverseColumns,drive_join _ (ih _)]
    rfl

#print axioms subtract_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem subtract_one (xs : Columns) (p : Bool × Bool) (a t z v : Tape) :
    let r := subtractColumns false xs
    drive subTable (8*xs.length+3) (.loop p,columnTape xs a,true::t,z,v) =
      some (.loop (p.1,p.2 && !r.2),columnTape r.1 a,t,z,true::v) := by
  intro r
  have st : drive subTable 1 (.loop p,columnTape xs a,true::t,z,v) =
      some (.read p false,columnTape xs a,t,false::z,true::v) := rfl
  have h := subtract_read xs p false a t (false::z) (true::v)
  have g := subtract_back r.1 (p.1,p.2 && !r.2) a t (false::z) (true::v)
  rw [show r.1.length = xs.length from (borrow_columns xs false).1] at g
  rw [show 8*xs.length+3 = 1+((4*xs.length+1)+(4*xs.length+1)) by omega,
    drive_join _ st,drive_join _ h,drive_join _ g]
  rfl

#print axioms subtract_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
