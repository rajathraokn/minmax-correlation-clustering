import CorrelationClustering.AstraDeviceRowPack

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive FanPC where
  | start | count | load | next | init | copy | mark | back | put | erase | done
  deriving Fintype

/-- Copy the U mask into each call. Its length simultaneously
generates the unary input for that call's counter. -/
def fanTable : Table FanPC
  | .start, _ => some (.count,.stay,.stay,.push false,.stay)
  | .count, (_,_,_,some true) => some (.count,.stay,.stay,.push true,.pop)
  | .count, _ => some (.load,.stay,.stay,.stay,.pop)
  | .load, (_,_,_,some d) => some (.load,.stay,.push d,.stay,.pop)
  | .load, _ => some (.next,.stay,.stay,.stay,.stay)
  | .next, (_,_,some true,_) => some (.init,.push false,.stay,.pop,.push false)
  | .init, _ => some (.copy,.stay,.stay,.push false,.stay)
  | .copy, (_,some b,_,_) => some (.mark,.push true,.pop,.push b,.push b)
  | .mark, _ => some (.copy,.push true,.stay,.push true,.push true)
  | .copy, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (_,_,some true,_) => some (.put,.stay,.stay,.pop,.stay)
  | .put, (_,_,some b,_) => some (.back,.stay,.push b,.pop,.stay)
  | .back, _ => some (.next,.push true,.stay,.pop,.stay)
  | .next, _ => some (.erase,.stay,.stay,.pop,.stay)
  | .erase, (_,some _,_,_) => some (.erase,.stay,.pop,.stay,.stay)
  | .erase, _ => some (.done,.stay,.push false,.stay,.stay)
  | _, _ => none

theorem fan_count (k : ℕ) (z u : Tape) :
    drive fanTable (k+1) (.count,[],[],z,unary k ++ (false::u)) =
      some (.load,[],[],unary k ++ z,u) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have e : unary (k+1) ++ z = unary k ++ (true::z) := by
      unfold unary
      rw [List.replicate_add,List.append_assoc]
      rfl
    rw [e]
    exact ih _

#print axioms fan_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem fan_load (z t u : Tape) :
    drive fanTable (u.length+1) (.load,[],t,z,u) =
      some (.next,[],u.reverse ++ t,z,[]) := by
  induction u generalizing t with
  | nil => rfl
  | cons d u ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::t)

#print axioms fan_load
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem fan_copy (x y a z u : Tape) :
    drive fanTable (2*x.length+1) (.copy,protect (unary y.length) a,x,protect y z,protect y u) =
      some (.back,protect (unary (x.length+y.length)) a,[],protect (x.reverse ++ y) z,
        protect (x.reverse ++ y) u) := by
  induction x generalizing y with
  | nil => simp only [List.length_nil,Nat.zero_add,Nat.mul_zero]; rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega,
      show x.length+1+y.length = x.length+(y.length+1) by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms fan_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem fan_back (x a t z u : Tape) :
    drive fanTable (2*x.length+1) (.back,a,t,protect x z,u) =
      some (.next,true::a,x.reverse ++ t,z,u) := by
  induction x generalizing t with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::t)

#print axioms fan_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem fan_one (x a z u : Tape) :
    drive fanTable (4*x.length+4) (.next,a,x.reverse,true::z,u) =
      some (.next,true::protect (unary x.length) a,x.reverse,z,protect x u) := by
  have start : drive fanTable 2 (.next,a,x.reverse,true::z,u) =
      some (.copy,protect [] a,x.reverse,protect [] z,protect [] u) := rfl
  have b := fan_copy x.reverse [] a z u
  have c := fan_back x (protect (unary x.length) a) [] z (protect x u)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,List.length_nil,Nat.add_zero,show unary 0 = [] by rfl] at b c
  rw [show 4*x.length+4 = 2+((2*x.length+1)+(2*x.length+1)) by omega,
    drive_join _ start,drive_join _ b]
  exact c

#print axioms fan_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
