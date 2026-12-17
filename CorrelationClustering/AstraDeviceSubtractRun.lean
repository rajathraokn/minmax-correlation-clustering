import CorrelationClustering.AstraDeviceSubtract

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def withinColumns (xs : Columns) (k : ℕ) :=
  decide (columnValue Prod.fst xs * k ≤ columnValue Prod.snd xs)

theorem subtract_step (xs : Columns) (k : ℕ) :
    let r := subtractColumns false xs
    (!r.2 && withinColumns r.1 k) = withinColumns xs (k+1) := by
  intro r
  have eq : columnValue Prod.fst r.1 = columnValue Prod.fst xs := (borrow_columns xs false).2.1
  have h : (r.2 = false ↔ columnValue Prod.fst xs ≤ columnValue Prod.snd xs) ∧
      (r.2 = false → columnValue Prod.snd r.1 + columnValue Prod.fst xs = columnValue Prod.snd xs) :=
    borrow_test xs
  rw [Bool.eq_iff_iff]
  simp only [withinColumns,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,eq,Nat.mul_succ]
  constructor
  · rintro ⟨e,g⟩
    have := h.2 e
    omega
  · intro g
    have e := h.1.mpr (by omega)
    exact ⟨e,by have := h.2 e; omega⟩

#print axioms subtract_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem subtract_many (k : ℕ) (xs : Columns) (neg ok : Bool) (a t z v : Tape) :
    ∃ ys : Columns, ys.length = xs.length ∧
      drive subTable (k*(8*xs.length+3)+1)
        (.loop (neg,ok),columnTape xs a,unary k ++ (false::t),z,v) =
        some (.restore (neg || (ok && withinColumns xs k)),columnTape ys a,false::t,z,unary k ++ v) := by
  induction k generalizing xs ok v with
  | zero =>
    refine ⟨xs,rfl,?_⟩
    simp only [withinColumns,Nat.mul_zero,Nat.zero_le,decide_true,Bool.and_true,zero_mul]
    rfl
  | succ k ih =>
    let r := subtractColumns false xs
    have l : r.1.length = xs.length := (borrow_columns xs false).1
    obtain ⟨ys,e,g⟩ := ih r.1 (ok && !r.2) (true::v)
    refine ⟨ys,e.trans l,?_⟩
    have b : (!r.2 && withinColumns r.1 k) = withinColumns xs (k+1) := subtract_step xs k
    rw [l,Bool.and_assoc,b] at g
    have h := subtract_one xs (neg,ok) a (unary k ++ (false::t)) z v
    rw [Nat.succ_mul,Nat.add_comm (_ * _),Nat.add_assoc,
      show unary (k+1) ++ v = unary k ++ (true::v) by
        rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    change drive subTable _ (.loop (neg,ok),columnTape xs a,true::(unary k ++ (false::t)),z,v) = _
    rw [drive_join _ h]
    exact g

#print axioms subtract_many
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem subtract_restore (k : ℕ) (b : Bool) (a t z v : Tape) :
    drive subTable (k+1) (.restore b,a,t,z,unary k ++ (false::v)) =
      some (.clear b,a,unary k ++ t,z,v) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) ++ t = unary k ++ (true::t) by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::t)

#print axioms subtract_restore
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem subtract_clear (xs : Columns) (b : Bool) (a t z v : Tape) :
    drive subTable (3*xs.length+1) (.clear b,columnTape xs a,t,z,v) =
      some (.next,a,t,z,b::v) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    rw [List.length_cons,show 3*(xs.length+1)+1 = (3*xs.length+1)+3 by omega]
    exact ih

#print axioms subtract_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def subtractCost (k w : ℕ) := 2+((k*(8*w+3)+1)+((k+1)+(3*w+1)))

theorem subtract_run (k : ℕ) (xs : Columns) (neg : Bool) (a t z v : Tape) :
    let s := unary k ++ (false::t)
    drive subTable (subtractCost k xs.length)
      (.next,true::neg::columnTape xs a,s,z,v) =
      some (.next,a,s,z,(neg || (decide (0 < k) && withinColumns xs k))::v) := by
  intro s
  have st : drive subTable 2 (.next,true::neg::columnTape xs a,s,z,v) =
      some (.loop (neg,decide (0 < k)),columnTape xs a,s,z,false::v) := by
    unfold s
    cases k <;> simp only [Nat.not_lt_zero,decide_false,Nat.succ_pos,decide_true] <;> rfl
  obtain ⟨ys,l,g⟩ := subtract_many k xs neg (decide (0 < k)) a t z (false::v)
  have h := subtract_restore k (neg || (decide (0 < k) && withinColumns xs k))
    (columnTape ys a) (false::t) z v
  unfold subtractCost
  rw [drive_join _ st]
  unfold s
  rw [drive_join _ g,drive_join _ h,← l]
  exact subtract_clear _ _ _ _ _ _

#print axioms subtract_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
