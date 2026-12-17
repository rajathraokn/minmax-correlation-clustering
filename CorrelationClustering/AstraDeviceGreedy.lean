import CorrelationClustering.AstraDeviceHeavyDriver

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive GreedyPC where
  | start | next | take | base (u : Bool) | pad (u : Bool) | read (ok : Bool) | test (ok : Bool)
  | mark (ok : Bool) | back (ok : Bool) | put (ok : Bool) | flag (ok : Bool) | write | done
  deriving Fintype

/-- Process the candidate list from the end. Scan only the selected-set
mask of the suffix against the corresponding row of threshold bits. -/
def greedyTable : Table GreedyPC
  | .start, _ => some (.next,.stay,.push false,.push false,.stay)
  | .next, (some true,_,_,_) => some (.take,.pop,.stay,.stay,.stay)
  | .next, _ => some (.done,.pop,.stay,.stay,.stay)
  | .take, (some u,_,_,_) => some (.base u,.pop,.stay,.push u,.stay)
  | .base u, _ => some (.pad u,.stay,.stay,.push true,.stay)
  | .pad u, _ => some (.read u,.stay,.stay,.push false,.stay)
  | .read ok, (_,some true,_,_) => some (.test ok,.stay,.pop,.stay,.stay)
  | .test ok, (_,some q,_,some b) =>
      some (.mark (ok && !(q && b)),.stay,.pop,.push q,.pop)
  | .mark ok, _ => some (.read ok,.stay,.stay,.push true,.stay)
  | .read ok, _ => some (.back ok,.stay,.stay,.stay,.stay)
  | .back ok, (_,_,some true,_) => some (.put ok,.stay,.stay,.pop,.stay)
  | .put ok, (_,_,some q,_) => some (.flag ok,.stay,.push q,.pop,.stay)
  | .flag ok, _ => some (.back ok,.stay,.push true,.stay,.stay)
  | .back ok, _ => some (.write,.stay,.push ok,.pop,.stay)
  | .write, _ => some (.next,.stay,.push true,.stay,.stay)
  | _, _ => none

variable {α : Type}

theorem greedy_read (q b : α → Bool) (cs : List α) (ok : Bool) (a t z v y : Tape) :
    drive greedyTable (3*cs.length+1)
      (.read ok,a,protect (cs.map q) t,protect y z,cs.map b ++ v) =
      some (.back (ok && !(cs.any fun c => q c && b c)),a,false::t,
        protect ((cs.map q).reverse ++ y) z,v) := by
  induction cs generalizing ok y with
  | nil => simp only [List.any_nil,Bool.not_false,Bool.and_true]; rfl
  | cons c cs ih =>
    rw [List.length_cons,show 3*(cs.length+1)+1 = (3*cs.length+1)+3 by omega]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.any_cons,Bool.not_or,← Bool.and_assoc]
    exact ih (ok && !(q c && b c)) (q c::y)

#print axioms greedy_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem greedy_back (x y a t z v : Tape) (ok : Bool) :
    drive greedyTable (3*x.length+2) (.back ok,a,protect y t,protect x z,v) =
      some (.next,a,protect (ok::(x.reverse ++ y)) t,z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+2 = (3*x.length+2)+3 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms greedy_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {α : Type}

theorem greedy_one (q b : α → Bool) (cs : List α) (u : Bool) (a t z v : Tape) :
    drive greedyTable (6*cs.length+7)
      (.next,true::u::a,protect (cs.map q) t,z,cs.map b ++ v) =
      some (.next,a,protect ((u && !(cs.any fun c => q c && b c))::cs.map q) t,true::u::z,v) := by
  have start : drive greedyTable 4
      (.next,true::u::a,protect (cs.map q) t,z,cs.map b ++ v) =
      some (.read u,a,protect (cs.map q) t,protect [] (true::u::z),cs.map b ++ v) := rfl
  have g := greedy_read q b cs u a t (true::u::z) v []
  have h := greedy_back (cs.map q).reverse [] a t (true::u::z) v
    (u && !(cs.any fun c => q c && b c))
  simp only [List.append_nil,List.length_reverse,List.length_map,List.reverse_reverse] at g h
  rw [show 6*cs.length+7 = 4+((3*cs.length+1)+(3*cs.length+2)) by omega,
    drive_join _ start,drive_join _ g]
  exact h

#print axioms greedy_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
