import CorrelationClustering.AstraDeviceStencilRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive RepeatPC where
  | start | load | copy | mark | back | put | again | clear | done
  deriving Fintype

/-- Write one protected copy per bit of U and one for the final
query. Use the first and third stacks only above their saved data. -/
def repeatTable : Table RepeatPC
  | .start, _ => some (.load,.push false,.stay,.stay,.stay)
  | .load, (_,_,_,some b) => some (.load,.push true,.push b,.stay,.pop)
  | .load, _ => some (.copy,.stay,.stay,.push false,.push false)
  | .copy, (_,some b,_,_) => some (.mark,.stay,.pop,.push b,.push b)
  | .mark, _ => some (.copy,.stay,.stay,.push true,.push true)
  | .copy, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (_,_,some true,_) => some (.put,.stay,.stay,.pop,.stay)
  | .put, (_,_,some b,_) => some (.back,.stay,.push b,.pop,.stay)
  | .back, _ => some (.again,.stay,.stay,.pop,.stay)
  | .again, (some true,_,_,_) => some (.copy,.pop,.stay,.push false,.push false)
  | .again, _ => some (.clear,.pop,.stay,.stay,.stay)
  | .clear, (_,some _,_,_) => some (.clear,.stay,.pop,.stay,.stay)
  | .clear, _ => some (.done,.stay,.push false,.stay,.stay)
  | _, _ => none

theorem repeat_load (x a t z : Tape) :
    drive repeatTable (x.length+1) (.load,a,t,z,x) =
      some (.copy,unary x.length ++ a,x.reverse ++ t,protect [] z,protect [] []) := by
  induction x generalizing a t with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show unary (x.length+1) = unary x.length ++ [true] by
      unfold unary; rw [List.replicate_add]; rfl]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::a) (d::t)

#print axioms repeat_load
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem repeat_copy (x y a z u : Tape) :
    drive repeatTable (2*x.length+1) (.copy,a,x,protect y z,protect y u) =
      some (.back,a,[],protect (x.reverse ++ y) z,protect (x.reverse ++ y) u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms repeat_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem repeat_back (x a t z u : Tape) :
    drive repeatTable (2*x.length+1) (.back,a,t,protect x z,u) =
      some (.again,a,x.reverse ++ t,z,u) := by
  induction x generalizing t with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::t)

#print axioms repeat_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem repeat_one (x a z u : Tape) :
    drive repeatTable (4*x.length+2) (.copy,a,x.reverse,protect [] z,protect [] u) =
      some (.again,a,x.reverse,z,protect x u) := by
  have h := repeat_copy x.reverse [] a z u
  have g := repeat_back x a [] z (protect x u)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h g
  rw [show 4*x.length+2 = (2*x.length+1)+(2*x.length+1) by omega,drive_join _ h]
  exact g

#print axioms repeat_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem repeat_many (n : ℕ) (x a z u : Tape) :
    drive repeatTable (n*(4*x.length+3)) (.again,unary n ++ (false::a),x.reverse,z,u) =
      some (.again,false::a,x.reverse,z,repeatedMask false x n u) := by
  induction n generalizing u with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    have start : drive repeatTable 1 (.again,unary (n+1) ++ (false::a),x.reverse,z,u) =
        some (.copy,unary n ++ (false::a),x.reverse,protect [] z,protect [] u) := rfl
    rw [Nat.succ_mul,Nat.add_comm,show 4*x.length+3 = 1+(4*x.length+2) by omega,
      Nat.add_assoc,drive_join _ start,drive_join _ (repeat_one x _ z u)]
    rw [show 1+(4*x.length+2) = 4*x.length+3 by omega]
    exact ih _

#print axioms repeat_many
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def repeatCost (n : ℕ) := 6*n+6+n*(4*n+3)

theorem repeat_run (x a z : Tape) :
    Stops repeatTable (.start,a,[],z,x)
      (.done,a,[false],z,repeatedMask false x x.length (protect x [])) (repeatCost x.length) := by
  have clear (t v : Tape) : Stops repeatTable (.clear,a,t,z,v) (.done,a,[false],z,v) (t.length+1) := by
    induction t with
    | nil => exact ⟨rfl,rfl⟩
    | cons b t ih => exact ⟨ih.1,rfl⟩
  let v := repeatedMask false x x.length (protect x [])
  have d : Stops repeatTable (.again,false::a,x.reverse,z,v) (.done,a,[false],z,v)
      (x.reverse.length+2) := ⟨(clear x.reverse v).1,rfl⟩
  rw [List.length_reverse] at d
  have first : drive repeatTable 1 (.start,a,[],z,x) = some (.load,false::a,[],z,x) := rfl
  have h := repeat_load x (false::a) [] z
  rw [List.append_nil] at h
  rw [show repeatCost x.length = 1+((x.length+1)+((4*x.length+2)+
    (x.length*(4*x.length+3)+(x.length+2)))) by unfold repeatCost; omega]
  exact stops_after first (stops_after h (stops_after (repeat_one x _ z [])
    (stops_after (repeat_many x.length x a z (protect x [])) d)))

#print axioms repeat_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
