import CorrelationClustering.AstraDeviceStencilRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive SpoolPC where
  | start | rev | tag | lead | store | save | mark | raw | pair | back | restore
  | h1 | h2 | h3 | h4 | h5 | key | bit | data | tip | stop | again | keep | clear | done
  deriving Fintype

/-- Stack two contains one common row and child prefix. Restore it
after each copy, then add the current centre's default row. -/
def spool : Table SpoolPC
  | .start, _ => some (.rev,.stay,.stay,.stay,.push false)
  | .rev, (_,_,some b,_) => some (.tag,.stay,.stay,.pop,.push b)
  | .tag, _ => some (.rev,.stay,.stay,.stay,.push true)
  | .rev, _ => some (.lead,.stay,.stay,.stay,.stay)
  | .lead, _ => some (.store,.push false,.stay,.push false,.stay)
  | .store, (_,_,_,some true) => some (.save,.stay,.stay,.stay,.pop)
  | .save, (_,_,_,some b) => some (.mark,.push b,.stay,.push b,.pop)
  | .mark, _ => some (.store,.push true,.stay,.push true,.stay)
  | .store, _ => some (.raw,.push false,.stay,.push false,.pop)
  | .raw, (_,some b,_,_) => some (.pair,.push b,.pop,.push b,.stay)
  | .pair, _ => some (.raw,.push true,.stay,.push true,.stay)
  | .raw, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (some true,_,_,_) => some (.restore,.pop,.stay,.stay,.stay)
  | .restore, (some b,_,_,_) => some (.back,.pop,.push b,.stay,.stay)
  | .back, _ => some (.h1,.pop,.stay,.push false,.stay)
  | .h1, _ => some (.h2,.stay,.stay,.push true,.stay)
  | .h2, _ => some (.h3,.stay,.stay,.push true,.stay)
  | .h3, _ => some (.h4,.stay,.stay,.push true,.stay)
  | .h4, _ => some (.h5,.stay,.stay,.push false,.stay)
  | .h5, _ => some (.key,.stay,.stay,.push true,.stay)
  | .key, (some true,_,_,_) => some (.bit,.pop,.stay,.push true,.stay)
  | .bit, _ => some (.data,.stay,.stay,.push true,.stay)
  | .data, (some b,_,_,_) => some (.tip,.pop,.stay,.push b,.stay)
  | .tip, _ => some (.key,.stay,.stay,.push true,.stay)
  | .key, _ => some (.stop,.pop,.stay,.push false,.stay)
  | .stop, _ => some (.again,.stay,.stay,.push true,.stay)
  | .again, (some true,_,_,_) => some (.keep,.pop,.stay,.stay,.stay)
  | .keep, (some b,_,_,_) => some (.lead,.pop,.stay,.push b,.stay)
  | .again, _ => some (.clear,.pop,.stay,.stay,.stay)
  | .clear, (_,some _,_,_) => some (.clear,.stay,.pop,.stay,.stay)
  | .clear, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem spool_target (x a t z u : Tape) :
    drive spool (2*x.length+1) (.rev,a,t,x,protect z u) =
      some (.lead,a,t,[],protect (x.reverse ++ z) u) := by
  induction x generalizing z with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::z)

#print axioms spool_target
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem spool_store (x y a t z u : Tape) :
    drive spool (3*x.length+1) (.store,protect y a,t,protect y z,protect x u) =
      some (.raw,protect [] (protect (x.reverse ++ y) a),t,
        protect [] (protect (x.reverse ++ y) z),u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms spool_store
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem spool_raw (x a t z u : Tape) :
    drive spool (2*t.length+1) (.raw,protect x a,t,protect x z,u) =
      some (.back,protect (t.reverse ++ x) a,[],protect (t.reverse ++ x) z,u) := by
  induction t generalizing x with
  | nil => rfl
  | cons d t ih =>
    rw [List.length_cons,show 2*(t.length+1)+1 = (2*t.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::x)

#print axioms spool_raw
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem spool_back (x a t y z u : Tape) :
    drive spool (2*x.length+6) (.back,protect x a,t,protect y z,u) =
      some (.key,a,x.reverse ++ t,protect (false::true::false::y) z,u) := by
  induction x generalizing t with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+6 = (2*x.length+6)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::t)

#print axioms spool_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem spool_key (x a t y z u : Tape) :
    drive spool (4*x.length+2) (.key,protect x a,t,protect y z,u) =
      some (.again,a,t,protect ((protect x []).reverse ++ y) z,u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 4*(x.length+1)+2 = (4*x.length+2)+1+1+1+1 by omega]
    rw [show protect (d::x) [] = true::d::protect x [] by rfl]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::true::y)

#print axioms spool_key
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
