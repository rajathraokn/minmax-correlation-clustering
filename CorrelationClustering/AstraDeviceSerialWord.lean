import CorrelationClustering.AstraDeviceDepthEcho

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- The counter is above the first mask. During a comparison stack four
   holds its reversed prefix above the second mask. -/
abbrev ResumeRow := Option (Bool × Option Bool)

inductive SerialPC where
  | start | roll (m : Option Bool)
  | plus (m : Option Bool) (c : Bool) | addBit (m : Option Bool) (c : Bool)
  | addTag (m : Option Bool) (c : Bool)
  | save (m : Bool) | mark | seed
  | back (r : ResumeRow) | put (r : ResumeRow) | tag (r : ResumeRow)
  | rows | cell (m : Bool) (b : Option Bool)
  | check (m : Bool) (b : Option Bool) (e : Bool)
  | digit (m : Bool) (b : Option Bool) (e : Bool)
  | tick (m : Bool) (b : Option Bool) (e : Bool)
  | outer (m : Bool) (b : Option Bool)
  | inner (m : Bool) (b : Option Bool) (o : Bool)
  | flag (m : Bool) | clear | erase | done
  deriving Fintype

def resumeRow : ResumeRow → SerialPC
  | none => .rows
  | some (m,b) => .outer m b

def scanSerial : Table SerialPC
  | .start,_ => some (.roll none,.stay,.stay,.stay,.push false)
  | .roll m,_ => some (.plus m true,.stay,.stay,.stay,.push false)
  | .plus m c,(_,_,some true,_) => some (.addBit m c,.stay,.stay,.pop,.stay)
  | .addBit m c,(_,_,some x,_) =>
    some (.addTag m (c && (x == true)),.stay,.stay,.pop,.push (x ^^ c))
  | .addTag m c,_ => some (.plus m c,.stay,.stay,.stay,.push true)
  | .plus m _,(_,_,some false,_) => some (m.elim .seed SerialPC.save,.stay,.stay,.pop,.stay)
  | .save m,_ => some (.mark,.stay,.stay,.push m,.stay)
  | .mark,_ => some (.seed,.stay,.stay,.push true,.stay)
  | .seed,_ => some (.back none,.stay,.stay,.push false,.stay)
  | .back r,(_,_,_,some true) => some (.put r,.stay,.stay,.stay,.pop)
  | .put r,(_,_,_,some x) => some (.tag r,.stay,.stay,.push x,.pop)
  | .tag r,_ => some (.back r,.stay,.stay,.push true,.stay)
  | .back r,(_,_,_,some false) => some (resumeRow r,.stay,.stay,.stay,.pop)
  | .rows,(some true,_,_,_) => some (.cell false none,.pop,.stay,.stay,.stay)
  | .rows,(some false,_,_,_) => some (.clear,.pop,.stay,.stay,.stay)
  | .cell m b,(some true,_,_,_) => some (.check m b true,.pop,.stay,.stay,.push false)
  | .check m b e,(_,some true,some true,_) => some (.digit m b e,.stay,.pop,.pop,.stay)
  | .digit m b e,(_,some y,some x,_) =>
    some (.tick m b (e && (x == y)),.stay,.pop,.pop,.push x)
  | .tick m b e,_ => some (.check m b e,.stay,.stay,.stay,.push true)
  | .check m b e,(_,some false,some false,_) =>
    some (.back (some (m || e,b)),.stay,.pop,.stay,.stay)
  | .outer m b,(some o,_,_,_) => some (.inner m b o,.pop,.stay,.stay,.stay)
  | .inner m b o,(some i,_,_,_) => some (.cell m (latch b o (o && !i)),.pop,.stay,.stay,.stay)
  | .cell m b,(some false,_,_,_) =>
    some (.flag m,.pop,.stay,.stay,.push (m && b.getD false))
  | .flag m,_ => some (.roll (some m),.stay,.stay,.stay,.push true)
  | .clear,(_,_,some true,_) => some (.erase,.stay,.stay,.pop,.stay)
  | .erase,_ => some (.clear,.stay,.stay,.pop,.stay)
  | .clear,(_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | _,_ => none

theorem serial_back (r : ResumeRow) (x y a t z v : Tape) :
    drive scanSerial (3*x.length+1) (.back r,a,t,protect y z,protect x v) =
      some (resumeRow r,a,t,protect (x.reverse ++ y) z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons c x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (c::y)

theorem serial_compare (x y : Tape) (len : x.length = y.length)
    (m : Bool) (b : Option Bool) (e : Bool) (u a t z v : Tape) :
    drive scanSerial (3*x.length+1) (.check m b e,a,protect y t,protect x z,protect u v) =
      some (.back (some (m || (e && decide (x = y)),b)),a,t,protect [] z,
        protect (x.reverse ++ u) v) := by
  induction x generalizing y e u with
  | nil =>
    cases y with
    | nil => cases e <;> rfl
    | cons => simp at len
  | cons c x ih =>
    cases y with
    | nil => simp at len
    | cons d y =>
      have eq : (e && decide (c::x = d::y)) = ((e && (c == d)) && decide (x = y)) := by
        cases c <;> cases d <;> simp
      rw [eq,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
      exact ih y (by simpa using len) _ (c::u)

theorem serial_pair (x y : Fin n) (m : Bool) (b : Option Bool) (a t z v : Tape) :
    drive scanSerial (6*labelWidth n+2)
      (.check m b true,a,protect (wordBits (some y)) t,protect (wordBits (some x)) z,protect [] v) =
      some (.outer (m || decide (x = y)) b,a,t,protect (wordBits (some x)) z,v) := by
  have g := serial_compare (wordBits (some x)) (wordBits (some y))
    (by simp [wordBits,field_length]) m b true [] a t z v
  have h := serial_back (some (m || decide (x = y),b)) (wordBits (some x)).reverse [] a t z v
  simp only [Bool.true_and,wordBits_eq,List.reverse_reverse,List.append_nil,List.length_reverse,
    show (wordBits (some x)).length = labelWidth n from field_length _ _] at g h
  rw [show 6*labelWidth n+2 = 3*labelWidth n+1+(3*labelWidth n+1) by omega,drive_join _ g]
  exact h

#print axioms serial_back
#print axioms serial_compare
#print axioms serial_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
