import CorrelationClustering.AstraDeviceBuiltRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive SeekKeyPC where
  | next | cmp (eq : Bool) | both (eq : Bool) | left | right | tag (eq : Bool) | wait
  | beginKey (hit : Bool) | back (hit : Bool) | put (hit : Bool) | mark (hit : Bool)
  | label (hit : Bool) | bit (hit : Bool) | flag (hit : Bool) | restore | done
  deriving Fintype

def ifMiss (hit x : Bool) : Edit := if hit then .stay else .push x
def ifHit (hit x : Bool) : Edit := if hit then .push x else .stay

/-- Compare framed keys of arbitrary lengths. Stack three holds the
reversed target above earlier answers. Stack four logs every popped
table bit so an early hit can restore the full table. -/
def seekKeys : Table SeekKeyPC
  | .next, (some true,_,_,_) => some (.cmp true,.pop,.stay,.push false,.stay)
  | .next, _ => some (.done,.pop,.stay,.stay,.stay)
  | .cmp b, (some true,some true,_,_) => some (.both b,.pop,.pop,.stay,.push true)
  | .cmp _, (some true,some false,_,_) => some (.left,.pop,.stay,.stay,.stay)
  | .cmp _, (some false,some true,_,_) => some (.right,.stay,.pop,.stay,.push true)
  | .cmp b, (some false,some false,_,_) => some (.beginKey b,.pop,.pop,.stay,.push false)
  | .both b, (some x,some y,_,_) => some (.tag (b && (x == y)),.pop,.pop,.push x,.push y)
  | .left, (some x,_,_,_) => some (.tag false,.pop,.stay,.push x,.stay)
  | .right, (_,some y,_,_) => some (.wait,.stay,.pop,.stay,.push y)
  | .tag b, _ => some (.cmp b,.stay,.stay,.push true,.stay)
  | .wait, _ => some (.cmp false,.stay,.stay,.stay,.stay)
  | .beginKey h, _ => some (.back h,ifMiss h false,.stay,.stay,.stay)
  | .back h, (_,_,some true,_) => some (.put h,.stay,.stay,.pop,.stay)
  | .put h, (_,_,some x,_) => some (.mark h,ifMiss h x,.stay,.pop,.stay)
  | .mark h, _ => some (.back h,ifMiss h true,.stay,.stay,.stay)
  | .back h, _ => some (.label h,.stay,.stay,.stay,.stay)
  | .label h, (_,some true,_,_) => some (.bit h,.stay,.pop,.stay,.push true)
  | .bit h, (_,some x,_,_) => some (.flag h,.stay,.pop,ifHit h x,.push x)
  | .flag h, _ => some (.label h,.stay,.stay,ifHit h true,.stay)
  | .label h, _ => some (if h then .restore else .cmp true,.stay,.pop,.stay,.push false)
  | .restore, (_,_,_,some x) => some (.restore,.stay,.push x,.stay,.pop)
  | .restore, _ => some (.next,.stay,.stay,.stay,.stay)
  | _, _ => none

def logged (x v : Tape) := (protect x []).reverse ++ v

theorem seek_move (b : Bool) (x v : Tape) :
    logged (b::x) v = logged x (b::true::v) := by
  change (true::b::protect x []).reverse ++ v = _
  simp [logged]

#print axioms seek_move
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem seek_cmp (b : Bool) (x y a t z v : Tape) :
    drive seekKeys (3*max x.length y.length+1) (.cmp b,protect x a,protect y t,z,v) =
      some (.beginKey (b && decide (x = y)),a,t,tagged x.reverse ++ z,logged y v) := by
  induction x generalizing y b z v with
  | nil =>
    induction y generalizing b v with
    | nil => cases b <;> rfl
    | cons d y ih =>
      rw [List.length_nil,List.length_cons,Nat.zero_max,seek_move,
        show 3*(y.length+1)+1 = 3*y.length+1+3 by omega]
      have h := ih false (d::true::v)
      simp only [List.length_nil,Nat.zero_max,Bool.false_and] at h
      simpa only [reduceCtorEq,decide_false,Bool.and_false] using h
  | cons c x ih =>
    rw [List.length_cons,List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    cases y with
    | nil =>
      rw [List.length_nil,Nat.max_zero,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega]
      have h := ih false [] (true::c::z) v
      simp only [List.length_nil,Nat.max_zero,Bool.false_and] at h
      simpa only [reduceCtorEq,decide_false,Bool.and_false] using h
    | cons d y =>
      rw [List.length_cons,seek_move,← compare_tail,
        show 3*max (x.length+1) (y.length+1)+1 = 3*max x.length y.length+1+3 by omega]
      exact ih (b && (c == d)) y (true::c::z) (d::true::v)

#print axioms seek_cmp
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
