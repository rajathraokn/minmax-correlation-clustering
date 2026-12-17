import CorrelationClustering.AstraDeviceCleanGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive SeekPC where
  | seek | check (b : Bool) | cmp (b : Bool) | short
  | back (b : Bool) | mark (b : Bool) | skip | skipBit | clear | drop | ready
  deriving Fintype

/-- Each child has a framed mask followed by a framed row tape. A
short or long key misses. Stack three keeps the parent's label. -/
def seekChild : Table SeekPC
  | .seek, (_,some true,_,_) => some (.check true,.stay,.pop,.stay,.stay)
  | .seek, _ => some (.clear,.stay,.pop,.stay,.stay)
  | .check b, (some true,some true,_,_) => some (.cmp b,.pop,.pop,.stay,.stay)
  | .check _, (_,some true,_,_) => some (.short,.stay,.pop,.stay,.stay)
  | .check b, (x,_,_,_) => some (.back (b && (x == some false)),.stay,.pop,.stay,.stay)
  | .short, _ => some (.check false,.stay,.pop,.stay,.stay)
  | .cmp b, (some x,some y,_,_) => some (.check (b && (x == y)),.pop,.pop,.stay,.push x)
  | .back b, (_,_,_,some x) => some (.mark b,.push x,.stay,.stay,.pop)
  | .mark b, _ => some (.back b,.push true,.stay,.stay,.stay)
  | .back b, _ => some (if b then .clear else .skip,.stay,.stay,.stay,.stay)
  | .skip, (_,some true,_,_) => some (.skipBit,.stay,.pop,.stay,.stay)
  | .skipBit, _ => some (.skip,.stay,.pop,.stay,.stay)
  | .skip, _ => some (.seek,.stay,.pop,.stay,.stay)
  | .clear, (some true,_,_,_) => some (.drop,.pop,.stay,.stay,.stay)
  | .drop, _ => some (.clear,.pop,.stay,.stay,.stay)
  | .clear, _ => some (.ready,.pop,.stay,.push false,.push false)
  | _, _ => none

theorem child_compare (b : Bool) (x y a t z v : Tape) :
    drive seekChild (2*y.length+1) (.check b,protect x a,protect y t,z,v) =
      some (.back (b && decide (x = y)),protect (x.drop y.length) a,t,z,
        (x.take y.length).reverse ++ v) := by
  induction y generalizing b x v with
  | nil => cases x <;> cases b <;> rfl
  | cons d y ih =>
    rw [List.length_cons,show 2*(y.length+1)+1 = (2*y.length+1)+1+1 by omega]
    cases x with
    | nil =>
      cases b <;> simpa using ih false [] v
    | cons c x =>
      rw [← compare_tail]
      simp only [List.take_succ_cons,List.drop_succ_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append]
      exact ih (b && (c == d)) x (c::v)

#print axioms child_compare
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_back (b : Bool) (x y a t z : Tape) :
    drive seekChild (2*y.length+1) (.back b,protect x a,t,z,y) =
      some ((if b then SeekPC.clear else SeekPC.skip),protect (y.reverse ++ x) a,t,z,[]) := by
  induction y generalizing x with
  | nil => rfl
  | cons c y ih =>
    rw [List.length_cons,show 2*(y.length+1)+1 = (2*y.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (c::x)

#print axioms child_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_skip (x y t z : Tape) :
    drive seekChild (2*y.length+1) (.skip,x,protect y t,z,[]) = some (.seek,x,t,z,[]) := by
  induction y with
  | nil => rfl
  | cons _ y ih =>
    rw [List.length_cons,show 2*(y.length+1)+1 = (2*y.length+1)+1+1 by omega]
    exact ih

#print axioms child_skip
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_ready (x a t z : Tape) :
    Stops seekChild (.clear,protect x a,t,z,[]) (.ready,a,t,false::z,[false]) (2*x.length+1) := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    exact ⟨ih.1,rfl⟩

#print axioms child_ready
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_record (x y a t z : Tape) :
    ∃ k ≤ 4*y.length+3, drive seekChild k (.seek,protect x a,true::protect y t,z,[]) =
      some ((if x = y then SeekPC.clear else SeekPC.skip),protect x a,t,z,[]) := by
  have h := child_compare true x y a t z []
  have g := child_back (decide (x = y)) (x.drop y.length) (x.take y.length).reverse a t z
  simp only [Bool.true_and,List.append_nil,List.reverse_reverse,List.take_append_drop,
    decide_eq_true_eq,List.length_reverse,List.length_take] at h g
  refine ⟨(2*y.length+1+(2*min y.length x.length+1))+1,by omega,?_⟩
  change drive seekChild (2*y.length+1+(2*min y.length x.length+1))
    (.check true,protect x a,protect y t,z,[]) = _
  rw [drive_join _ h]
  exact g

#print axioms child_record
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
