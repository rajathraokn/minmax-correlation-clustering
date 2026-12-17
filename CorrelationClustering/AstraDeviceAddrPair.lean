import CorrelationClustering.AstraDeviceDepthBook

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev AddrCell (n : ℕ) := Fin n × Fin n × Bool × Bool

def cellResult (p : AddrCell n) : QueryCell := (decide (p.1 = p.2.1),p.2.2)

def leftCells : List (AddrCell n) → Tape → Tape
  | [],a => false::a
  | (x,_,o,i)::xs,a => true::protect (wordBits (some x)) (o::i::leftCells xs a)

def rightCells : List (AddrCell n) → Tape → Tape
  | [],t => t
  | (_,y,_,_)::xs,t => protect (wordBits (some y)) (rightCells xs t)

inductive AddrPC where
  | start | rows | cell (m : Bool) (b : Option Bool)
  | check (m : Bool) (b : Option Bool) (e : Bool)
  | digit (m : Bool) (b : Option Bool) (e : Bool)
  | outer (m : Bool) (b : Option Bool)
  | inner (m : Bool) (b : Option Bool) (o : Bool)
  | mark | done
  deriving Fintype

def scanAddr : Table AddrPC
  | .start,_ => some (.rows,.stay,.stay,.push false,.push false)
  | .rows,(some true,_,_,_) => some (.cell false none,.pop,.stay,.stay,.stay)
  | .rows,(some false,_,_,_) => some (.done,.pop,.stay,.stay,.stay)
  | .cell m b,(some true,_,_,_) => some (.check m b true,.pop,.stay,.stay,.stay)
  | .check m b e,(some true,some true,_,_) => some (.digit m b e,.pop,.pop,.stay,.stay)
  | .digit m b e,(some x,some y,_,_) =>
    some (.check m b (e && (x == y)),.pop,.pop,.stay,.stay)
  | .check m b e,(some false,some false,_,_) => some (.outer (m || e) b,.pop,.pop,.stay,.stay)
  | .outer m b,(some o,_,_,_) => some (.inner m b o,.pop,.stay,.stay,.stay)
  | .inner m b o,(some i,_,_,_) => some (.cell m (latch b o (o && !i)),.pop,.stay,.stay,.stay)
  | .cell m b,(some false,_,_,_) =>
    some (.mark,.pop,.stay,.push m,.push (m && b.getD false))
  | .mark,_ => some (.rows,.stay,.stay,.push true,.push true)
  | _,_ => none

theorem addr_compare (x y : Tape) (len : x.length = y.length)
    (m : Bool) (b : Option Bool) (e : Bool) (a t z v : Tape) :
    drive scanAddr (2*x.length+1) (.check m b e,protect x a,protect y t,z,v) =
      some (.outer (m || (e && decide (x = y))) b,a,t,z,v) := by
  induction x generalizing y e with
  | nil =>
    cases y with
    | nil => cases e <;> rfl
    | cons => simp at len
  | cons u x ih =>
    cases y with
    | nil => simp at len
    | cons w y =>
      have eq : (e && decide (u::x = w::y)) = ((e && (u == w)) && decide (x = y)) := by
        cases u <;> cases w <;> simp
      rw [eq,List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
      exact ih y (by simpa using len) _

theorem addr_pair (x y : Fin n) (m : Bool) (b : Option Bool) (a t z v : Tape) :
    drive scanAddr (2*labelWidth n+1)
      (.check m b true,protect (wordBits (some x)) a,protect (wordBits (some y)) t,z,v) =
      some (.outer (m || decide (x = y)) b,a,t,z,v) := by
  have h := addr_compare (wordBits (some x)) (wordBits (some y))
    (by simp [wordBits,field_length]) m b true a t z v
  simp only [Bool.true_and,wordBits_eq,show (wordBits (some x)).length =
    labelWidth n from field_length _ _] at h
  exact h

#print axioms addr_compare
#print axioms addr_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
