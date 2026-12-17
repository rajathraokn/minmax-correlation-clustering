import CorrelationClustering.AstraDevicePickBook

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pick_back (x a t z v : Tape) :
    drive pickLabels (2*x.length+1) (.back,a,t,protect x z,v) =
      some (.rows,a,x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih (b::t)

theorem pick_skip (x a t z v : Tape) :
    drive pickLabels (2*x.length+1) (.skip,a,protect x t,z,v) = some (.erase,a,t,z,v) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih

theorem pick_erase (xs : List Tape) (a t z v : Tape) :
    drive pickLabels ((pickBook xs).length+1) (.erase,a,pickBook xs ++ false::t,z,v) =
      some (.done,a,t,z,v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := pick_skip x a (pickBook xs ++ false::t) z v
    rw [show (pickBook (x::xs)).length+1 =
        2*x.length+1+((pickBook xs).length+1)+1 by
          simp only [pickBook,List.length_cons,List.length_append,protect_length,List.length_nil]
          omega]
    simp only [pickBook,List.cons_append,List.append_assoc]
    rw [show protect x [] ++ (pickBook xs ++ false::t) =
      protect x (pickBook xs ++ false::t) by simp [protect]]
    exact (drive_join pickLabels h _).trans ih

def pickFeed : List Tape → Tape → Tape
  | [],a => false::a
  | bs::rs,a => true::(bs ++ pickFeed rs a)

def pickOut (xs rs : List Tape) :=
  (rs.reverse.map fun bs => (pickValue xs bs).reverse).flatten

theorem pick_one (xs : List Tape) (bs : Tape) (len : bs.length = xs.length) (w a t z v : Tape) :
    let m := (pickBook xs).length
    drive pickLabels (4*m+3) (.rows,true::(bs ++ a),pickBook xs ++ false::t,z,protect w v) =
      some (.rows,a,pickBook xs ++ false::t,z,protect ((pickValue xs bs).reverse ++ w) v) := by
  intro m
  have h := pick_book xs bs len false [] w a t z v
  simp only [Bool.false_eq_true,if_false,List.append_nil] at h
  have g := pick_back (pickBook xs).reverse a (false::t) z (protect ((pickValue xs bs).reverse ++ w) v)
  rw [List.reverse_reverse,List.length_reverse] at g
  rw [show 4*m+3 = (2*m+1+(2*m+1))+1 by omega]
  exact (drive_join pickLabels h _).trans g

theorem pick_many (xs rs : List Tape) (len : ∀ bs ∈ rs, bs.length = xs.length)
    (w a t z v : Tape) :
    let m := (pickBook xs).length
    drive pickLabels (rs.length*(4*m+3)+(m+2))
      (.rows,pickFeed rs a,pickBook xs ++ false::t,z,protect w v) =
      some (.done,a,t,z,protect (pickOut xs rs ++ w) v) := by
  intro m
  induction rs generalizing w with
  | nil =>
    rw [List.length_nil,zero_mul,zero_add]
    exact pick_erase xs a t z (protect w v)
  | cons bs rs ih =>
    have h := pick_one xs bs (len bs (by simp)) w (pickFeed rs a) t z v
    rw [List.length_cons,Nat.succ_mul,show rs.length*(4*m+3)+(4*m+3)+(m+2) =
      4*m+3+(rs.length*(4*m+3)+(m+2)) by omega]
    rw [pickFeed,drive_join pickLabels h]
    simp only [pickOut,List.reverse_cons,List.map_append,List.map_singleton,List.flatten_append,
      List.flatten_singleton,List.append_assoc]
    exact ih (fun bs hb => len bs (List.mem_cons_of_mem _ hb)) _

def pickCost (xs rs : List Tape) :=
  let m := (pickBook xs).length
  rs.length*(4*m+3)+(m+2)+1

theorem pick_labels (xs rs : List Tape) (len : ∀ bs ∈ rs, bs.length = xs.length)
    (a t z v : Tape) :
    Stops pickLabels (.start,pickFeed rs a,pickBook xs ++ false::t,z,v)
      (.done,a,t,z,protect (pickOut xs rs) v) (pickCost xs rs) := by
  have h := pick_many xs rs len [] a t z v
  simp only [List.append_nil] at h
  exact ⟨h,rfl⟩

#print axioms pick_back
#print axioms pick_skip
#print axioms pick_erase
#print axioms pick_one
#print axioms pick_many
#print axioms pick_labels
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
