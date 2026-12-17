import CorrelationClustering.AstraDeviceResidueBits

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def repeatBorrow (xs : Columns) : ℕ → Columns
  | 0 => xs
  | k+1 => (subtractColumns false (repeatBorrow xs k)).1

theorem repeat_width (xs : Columns) (k : ℕ) :
    (repeatBorrow xs k).length = xs.length ∧
    columnValue Prod.fst (repeatBorrow xs k) = columnValue Prod.fst xs := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨l,h,_⟩ := borrow_columns (repeatBorrow xs k) false
    exact ⟨l.trans ih.1,h.trans ih.2⟩

theorem repeat_residue (xs : Columns) (k : ℕ) (zero : columnValue Prod.snd xs = 0)
    (bound : k * columnValue Prod.fst xs < 2^xs.length) :
    let p := k * columnValue Prod.fst xs
    columnValue Prod.snd (repeatBorrow xs k) = if p = 0 then 0 else 2^xs.length - p := by
  induction k with
  | zero => simpa only [zero_mul,if_true] using zero
  | succ k ih =>
    rw [Nat.succ_mul] at bound
    specialize ih (by omega)
    have h := (borrow_columns (repeatBorrow xs k) false).2.2
    have le := column_bound Prod.snd (repeatBorrow xs (k+1))
    rw [(repeat_width xs (k+1)).1] at le
    change columnValue Prod.snd (repeatBorrow xs (k+1)) + _ + _ = _ at h
    rw [(repeat_width xs k).1,(repeat_width xs k).2,ih] at h
    simp only [Nat.succ_mul,Bool.toNat_false] at h ⊢
    cases e : (subtractColumns false (repeatBorrow xs k)).2 <;>
      simp only [e,Bool.toNat_false,Bool.toNat_true,mul_one,mul_zero] at h <;>
      split_ifs at h ⊢ <;> omega

def productTable : Table SubPC
  | .loop _,(_,some false,_,_) => none
  | q,t => subTable q t

theorem product_read (xs : Columns) (p : Bool × Bool) (c : Bool) (a t z v : Tape) :
    let r := subtractColumns c xs
    drive productTable (4*xs.length+1) (.read p c,columnTape xs a,t,z,v) =
      some (.back (p.1,p.2 && !r.2),false::a,t,reverseColumns r.1 z,v) := by
  induction xs generalizing c z with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨x,y⟩ := b
    rw [List.length_cons,show 4*(xs.length+1)+1 = (4*xs.length+1)+4 by omega]
    exact ih (takeDigit x y c).2 (true::(takeDigit x y c).1::x::z)

theorem product_back (xs : Columns) (p : Bool × Bool) (a t z v : Tape) :
    drive productTable (4*xs.length) (.back p,false::a,t,reverseColumns xs z,v) =
      some (.back p,columnTape xs a,t,z,v) := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨x,y⟩ := b
    rw [List.length_cons,show 4*(xs.length+1) = 4*xs.length+4 by omega,
      reverseColumns,drive_join _ (ih _)]
    rfl

theorem product_one (xs : Columns) (p : Bool × Bool) (a t z v : Tape) :
    let r := subtractColumns false xs
    drive productTable (8*xs.length+3) (.loop p,columnTape xs a,true::t,z,v) =
      some (.loop (p.1,p.2 && !r.2),columnTape r.1 a,t,z,true::v) := by
  intro r
  have st : drive productTable 1 (.loop p,columnTape xs a,true::t,z,v) =
      some (.read p false,columnTape xs a,t,false::z,true::v) := rfl
  have h := product_read xs p false a t (false::z) (true::v)
  have g := product_back r.1 (p.1,p.2 && !r.2) a t (false::z) (true::v)
  rw [show r.1.length = xs.length from (borrow_columns xs false).1] at g
  rw [show 8*xs.length+3 = 1+((4*xs.length+1)+(4*xs.length+1)) by omega,
    drive_join _ st,drive_join _ h,drive_join _ g]
  rfl

theorem repeat_drive (xs : Columns) (k : ℕ) (a t z v : Tape) :
    drive productTable (k*(8*xs.length+3))
      (.loop (false,false),columnTape xs a,unary k ++ t,z,v) =
      some (.loop (false,false),columnTape (repeatBorrow xs k) a,t,z,unary k ++ v) := by
  induction k generalizing t with
  | zero => rw [zero_mul]; rfl
  | succ k ih =>
    have g := product_one (repeatBorrow xs k) (false,false) a t z (unary k ++ v)
    rw [(repeat_width xs k).1] at g
    rw [Nat.succ_mul,show unary (k+1) = unary k ++ [true] from List.replicate_add ..,
      List.append_assoc,List.singleton_append,drive_join productTable (ih (true::t))]
    rw [← show unary (k+1) = unary k ++ [true] from List.replicate_add ..]
    exact g

theorem product_run (xs : Columns) (k : ℕ) (a t z v : Tape) :
    Stops productTable (.loop (false,false),columnTape xs a,unary k ++ false::t,z,v)
      (.loop (false,false),columnTape (repeatBorrow xs k) a,false::t,z,unary k ++ v)
      (k*(8*xs.length+3)) := by
  exact ⟨repeat_drive xs k a (false::t) z v,rfl⟩

#print axioms repeat_width
#print axioms repeat_residue
#print axioms product_read
#print axioms product_back
#print axioms product_one
#print axioms repeat_drive
#print axioms product_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
