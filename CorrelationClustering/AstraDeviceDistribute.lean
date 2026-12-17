import CorrelationClustering.AstraDeviceBroadcastRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive DistributePC where
  | load | take | next | tag | base | copy | mark | back | put | clear | move | out | count | done
  deriving Fintype

/-- Each bit of U triggers a copy of the pass stream. Preserve U
above the centre records until the pass stack is complete. -/
def distribute : Table DistributePC
  | .load, (_,_,_,some true) => some (.take,.stay,.stay,.stay,.pop)
  | .take, (_,_,_,some b) => some (.load,.stay,.push b,.stay,.pop)
  | .load, _ => some (.next,.push false,.stay,.stay,.pop)
  | .next, (_,_,_,some b) => some (.tag,.push b,.stay,.push true,.pop)
  | .tag, _ => some (.base,.push true,.stay,.push false,.stay)
  | .base, _ => some (.copy,.push false,.stay,.push false,.stay)
  | .copy, (_,some b,_,_) => some (.mark,.push b,.pop,.push b,.stay)
  | .mark, _ => some (.copy,.push true,.stay,.push true,.stay)
  | .copy, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (some true,_,_,_) => some (.put,.pop,.stay,.stay,.stay)
  | .put, (some b,_,_,_) => some (.back,.pop,.push b,.stay,.stay)
  | .back, _ => some (.next,.pop,.stay,.stay,.stay)
  | .next, _ => some (.clear,.stay,.stay,.stay,.stay)
  | .clear, (_,some _,_,_) => some (.clear,.stay,.pop,.stay,.stay)
  | .clear, _ => some (.move,.stay,.stay,.stay,.stay)
  | .move, (some true,_,_,_) => some (.out,.pop,.stay,.stay,.stay)
  | .out, (some b,_,_,_) => some (.move,.pop,.stay,.stay,.push b)
  | .move, _ => some (.count,.stay,.stay,.stay,.stay)
  | .count, (_,_,_,some b) => some (.count,.push true,.push b,.stay,.pop)
  | .count, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem distribute_load (x y a z u : Tape) :
    drive distribute (2*x.length+1) (.load,a,y,z,protect x u) =
      some (.next,false::a,x.reverse ++ y,z,u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms distribute_load
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem distribute_copy (x y a z u : Tape) :
    drive distribute (2*x.length+1) (.copy,protect y a,x,protect y z,u) =
      some (.back,protect (x.reverse ++ y) a,[],protect (x.reverse ++ y) z,u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms distribute_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem distribute_back (x y a z u : Tape) :
    drive distribute (2*x.length+1) (.back,protect x a,y,z,u) =
      some (.next,a,x.reverse ++ y,z,u) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms distribute_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem distribute_one (s a z u : Tape) (b : Bool) :
    drive distribute (4*s.length+5) (.next,a,s,z,b::u) =
      some (.next,true::b::a,s,protect s.reverse (false::true::z),u) := by
  have h := distribute_copy s [] (true::b::a) (false::true::z) u
  have g := distribute_back s.reverse [] (true::b::a) (protect s.reverse (false::true::z)) u
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h g
  have start : drive distribute 3 (.next,a,s,z,b::u) =
      some (.copy,protect [] (true::b::a),s,protect [] (false::true::z),u) := rfl
  rw [show 4*s.length+5 = 3+((2*s.length+1)+(2*s.length+1)) by omega,
    drive_join _ start,drive_join _ h]
  exact g

#print axioms distribute_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def copiedStreams (s : Tape) : ℕ → Tape → Tape
  | 0, z => z
  | k+1, z => copiedStreams s k (protect s.reverse (false::true::z))

theorem distribute_all (s a z u y : Tape) :
    drive distribute (u.length*(4*s.length+5)) (.next,protect y a,s,z,u) =
      some (.next,protect (u.reverse ++ y) a,s,copiedStreams s u.length z,[]) := by
  induction u generalizing z y with
  | nil => rw [List.length_nil,zero_mul]; rfl
  | cons b u ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,drive_join _ (distribute_one s _ z u b)]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih _ (b::y)

#print axioms distribute_all
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
