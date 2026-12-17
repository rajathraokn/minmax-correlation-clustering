import CorrelationClustering.AstraDevice

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive Phase where
  | seek
  | compare (same : Bool)
  | rewind (same : Bool)
  | restore (found : Bool)
  | halt (found : Bool)
  deriving Fintype, DecidableEq

/-- Stacks store the key, unread table, reversed key prefix and reversed
table prefix. One finite program works at every width, including zero. -/
def lookup : Table Phase
  | .seek, (_,some true,_,_) => some (.compare true,.stay,.pop,.stay,.push true)
  | .seek, _ => some (.restore false,.stay,.stay,.stay,.stay)
  | .compare b, (some x,some y,_,_) =>
      some (.compare (b && (x == y)),.pop,.pop,.push x,.push y)
  | .compare b, _ => some (.rewind b,.stay,.stay,.stay,.stay)
  | .rewind b, (_,_,some x,_) => some (.rewind b,.push x,.stay,.pop,.stay)
  | .rewind b, _ => some (if b then .restore true else .seek,.stay,.stay,.stay,.stay)
  | .restore b, (_,_,_,some y) => some (.restore b,.stay,.push y,.stay,.pop)
  | .restore b, _ => some (.halt b,.stay,.stay,.stay,.stay)
  | .halt _, _ => none

theorem lookup_front (key t h : Tape) :
    step lookup (.seek,key,true::t,[],h) = some (.compare true,key,t,[],true::h) := by
  rfl

#print axioms lookup_front
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem rewind_keys (b : Bool) (x y u v : Tape) :
    drive lookup (u.length+1) (.rewind b,x,y,u,v) =
      some ((if b then Phase.restore true else Phase.seek),u.reverse ++ x,y,[],v) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons,drive]
    change drive lookup (u.length+1) (.rewind b,a::x,y,u,v) = _
    rw [ih]
    simp

#print axioms rewind_keys
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem restore_table (b : Bool) (x y v : Tape) :
    Stops lookup (.restore b,x,y,[],v) (.halt b,x,v.reverse ++ y,[],[]) (v.length+1) := by
  refine ⟨?_,rfl⟩
  induction v generalizing y with
  | nil => rfl
  | cons a v ih =>
    rw [List.length_cons,drive]
    change drive lookup (v.length+1) (.restore b,x,a::y,[],v) = _
    rw [ih]
    simp

#print axioms restore_table
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
