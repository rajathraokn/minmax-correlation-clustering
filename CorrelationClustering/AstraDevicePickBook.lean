import CorrelationClustering.AstraDeviceDepthRings

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive PickPC where
  | start | rows | head (seen : Bool) | lead (seen take : Bool)
  | field (seen take : Bool) | hit (seen take : Bool)
  | bit (seen take : Bool) | tag (seen take : Bool) | last (seen : Bool)
  | back | put | erase | skip | next | done
  deriving Fintype

def ifPush (f b : Bool) : Edit := if f then .push b else .stay

/-- One copy of the label dictionary is restored after every row of tests. -/
def pickLabels : Table PickPC
  | .start,_ => some (.rows,.stay,.stay,.stay,.push false)
  | .rows,(some true,_,_,_) => some (.head false,.pop,.stay,.push false,.stay)
  | .rows,(some false,_,_,_) => some (.erase,.pop,.stay,.stay,.stay)
  | .head s,(some b,some true,_,_) =>
    some (.lead (s || b) (!s && b),.pop,.pop,.push true,.stay)
  | .lead s f,_ => some (.field s f,.stay,.stay,.push true,.stay)
  | .field s f,(_,some true,_,_) => some (.hit s f,.stay,.pop,.push true,.stay)
  | .hit s f,_ => some (.bit s f,.stay,.stay,.push true,.stay)
  | .bit s f,(_,some b,_,_) => some (.tag s f,.stay,.pop,.push b,ifPush f b)
  | .tag s f,_ => some (.field s f,.stay,.stay,.push true,ifPush f true)
  | .field s _,(_,some false,_,_) => some (.last s,.stay,.pop,.push false,.stay)
  | .last s,_ => some (.head s,.stay,.stay,.push true,.stay)
  | .head _,(_,some false,_,_) => some (.back,.stay,.stay,.stay,.stay)
  | .back,(_,_,some true,_) => some (.put,.stay,.stay,.pop,.stay)
  | .put,(_,_,some b,_) => some (.back,.stay,.push b,.pop,.stay)
  | .back,(_,_,some false,_) => some (.rows,.stay,.stay,.pop,.stay)
  | .erase,(_,some true,_,_) => some (.skip,.stay,.pop,.stay,.stay)
  | .skip,(_,some true,_,_) => some (.next,.stay,.pop,.stay,.stay)
  | .next,_ => some (.skip,.stay,.pop,.stay,.stay)
  | .skip,(_,some false,_,_) => some (.erase,.stay,.pop,.stay,.stay)
  | .erase,(_,some false,_,_) => some (.done,.stay,.pop,.stay,.stay)
  | _,_ => none

theorem pick_field (s f : Bool) (x y w a t z v : Tape) :
    drive pickLabels (4*x.length+2) (.field s f,a,protect x t,protect y z,protect w v) =
      some (.head s,a,t,protect ((protect x []).reverse ++ y) z,
        protect ((if f then x.reverse else []) ++ w) v) := by
  induction x generalizing y w with
  | nil => cases f <;> rfl
  | cons b x ih =>
    rw [show protect (b::x) [] = [true,b] ++ protect x [] from rfl,
      List.length_cons,show 4*(x.length+1)+2 = 4*x.length+2+1+1+1+1 by omega]
    cases f <;> simp only [List.reverse_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,Bool.false_eq_true,if_false,if_true,List.nil_append]
    · exact ih (b::true::y) w
    · exact ih (b::true::y) (b::w)

def pickBook : List Tape → Tape
  | [] => []
  | x::xs => true::(protect x [] ++ pickBook xs)

def pickValue : List Tape → Tape → Tape
  | x::xs,b::bs => if b then x else pickValue xs bs
  | _,_ => []

theorem pick_book (xs : List Tape) (bs : Tape) (len : bs.length = xs.length)
    (s : Bool) (y w a t z v : Tape) :
    drive pickLabels (2*(pickBook xs).length+1)
      (.head s,bs ++ a,pickBook xs ++ false::t,protect y z,protect w v) =
      some (.back,a,false::t,protect ((pickBook xs).reverse ++ y) z,
        protect ((if s then [] else (pickValue xs bs).reverse) ++ w) v) := by
  induction xs generalizing bs s y w with
  | nil =>
    have : bs = [] := List.length_eq_zero_iff.mp len
    subst bs
    cases s <;> cases a <;> rfl
  | cons x xs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have e : bs.length = xs.length := by simpa using len
      let g := s || b
      let f := !s && b
      have h := pick_field g f x (true::y) w (bs++a) (pickBook xs ++ false::t) z v
      have l : 2*(pickBook (x::xs)).length+1 =
          (4*x.length+2+(2*(pickBook xs).length+1))+1+1 := by
        simp only [pickBook,List.length_cons,List.length_append,protect_length,List.length_nil]
        omega
      rw [l]
      have r := (drive_join pickLabels h _).trans
        (ih bs e g ((protect x []).reverse ++ true::y) ((if f then x.reverse else []) ++ w))
      have c : (if g then [] else (pickValue xs bs).reverse) ++
          ((if f then x.reverse else []) ++ w) =
          (if s then [] else (pickValue (x::xs) (b::bs)).reverse) ++ w := by
        cases s <;> cases b <;> rfl
      rw [c] at r
      simp only [pickBook,List.cons_append,List.append_assoc,List.reverse_cons,
        List.reverse_append,List.singleton_append]
      rw [show protect x [] ++ (pickBook xs ++ false::t) =
        protect x (pickBook xs ++ false::t) by simp [protect]]
      exact r

#print axioms pick_field
#print axioms pick_book
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
