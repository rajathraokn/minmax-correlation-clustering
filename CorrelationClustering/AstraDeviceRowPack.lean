import CorrelationClustering.AstraDevicePrepareTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive RowPackPC where
  | start | next | lead | word | take | mark | part | read | flag | pool | push
  | back | put | reset | value | tag | count | erase | done
  deriving Fintype

/-- Stack one holds one reversed centre word above the common pool.
Stack two supplies pass-specific prefixes. Stack four counts passes
above the U mask and keeps temporary frames during a pass. -/
def rowPack : Table RowPackPC
  | .start, _ => some (.next,.stay,.stay,.stay,.push false)
  | .next, (_,some true,_,_) => some (.lead,.stay,.pop,.push true,.stay)
  | .lead, _ => some (.word,.stay,.stay,.push false,.push false)
  | .word, (some true,_,_,_) => some (.take,.pop,.stay,.stay,.stay)
  | .take, (some b,_,_,_) => some (.mark,.pop,.stay,.push b,.push b)
  | .mark, _ => some (.word,.stay,.stay,.push true,.push true)
  | .word, _ => some (.part,.pop,.stay,.push false,.stay)
  | .part, (_,some true,_,_) => some (.read,.stay,.pop,.stay,.stay)
  | .read, (_,some b,_,_) => some (.flag,.stay,.pop,.push b,.stay)
  | .flag, _ => some (.part,.stay,.stay,.push true,.stay)
  | .part, _ => some (.pool,.stay,.pop,.stay,.push false)
  | .pool, (some b,_,_,_) => some (.push,.pop,.stay,.push b,.push b)
  | .push, _ => some (.pool,.stay,.stay,.push true,.push true)
  | .pool, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (_,_,_,some true) => some (.put,.stay,.stay,.stay,.pop)
  | .put, (_,_,_,some b) => some (.back,.push b,.stay,.stay,.pop)
  | .back, _ => some (.reset,.push false,.stay,.stay,.pop)
  | .reset, (_,_,_,some true) => some (.value,.stay,.stay,.stay,.pop)
  | .value, (_,_,_,some b) => some (.tag,.push b,.stay,.stay,.pop)
  | .tag, _ => some (.reset,.push true,.stay,.stay,.stay)
  | .reset, _ => some (.count,.stay,.stay,.stay,.pop)
  | .count, _ => some (.next,.stay,.stay,.stay,.push true)
  | .next, _ => some (.erase,.stay,.pop,.stay,.stay)
  | .erase, (some _,_,_,_) => some (.erase,.pop,.stay,.stay,.stay)
  | .erase, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem row_word (x y t s z u : Tape) :
    drive rowPack (3*x.length+1) (.word,protect x t,s,protect y z,protect y u) =
      some (.part,t,s,protect [] (protect (x.reverse ++ y) z),protect (x.reverse ++ y) u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms row_word
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem row_part (x y t s z u : Tape) :
    drive rowPack (3*x.length+1) (.part,t,protect x s,protect y z,u) =
      some (.pool,t,s,protect (x.reverse ++ y) z,protect [] u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms row_part
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem row_pool (x y a s z u : Tape) :
    drive rowPack (2*x.length+1) (.pool,x,s,protect y z,protect a u) =
      some (.back,[],s,protect (x.reverse ++ y) z,protect (x.reverse ++ a) u) := by
  induction x generalizing y a with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y) (d::a)

#print axioms row_pool
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem row_back (x t s z u : Tape) :
    drive rowPack (2*x.length+1) (.back,t,s,z,protect x u) =
      some (.reset,protect [] (x.reverse ++ t),s,z,u) := by
  induction x generalizing t with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::t)

#print axioms row_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem row_reset (x y t s z u : Tape) :
    drive rowPack (3*x.length+2) (.reset,protect y t,s,z,protect x u) =
      some (.next,protect (x.reverse ++ y) t,s,z,true::u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+2 = (3*x.length+2)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms row_reset
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
