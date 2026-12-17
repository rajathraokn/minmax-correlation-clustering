import CorrelationClustering.AstraDeviceDepthAddr

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Use the delayed marker from book_word on both passes. Only the
   outward pass writes the row on stack two. Stack three holds the
   remaining row count beneath one temporary word. -/
inductive EchoPC where
  | start | next | base | read (d : Bool) | bit (d : Bool) | fwd (d : Bool)
  | back (d b : Bool) | copy (d : Bool) | count | done
  deriving Fintype

def echoTable : Table EchoPC
  | .start,_ => some (.next,.stay,.stay,.stay,.push false)
  | .next,(_,_,some true,_) => some (.base,.stay,.stay,.pop,.push true)
  | .base,_ => some (.read true,.stay,.stay,.stay,.push false)
  | .read true,(some false,_,_,_) => some (.read false,.stay,.stay,.stay,.stay)
  | .read false,(_,_,_,some false) => some (.next,.stay,.stay,.stay,.pop)
  | .read true,(some true,_,_,_) => some (.bit true,.pop,.stay,.push false,.stay)
  | .read false,(_,_,_,some true) => some (.bit false,.stay,.stay,.push false,.pop)
  | .bit true,(some b,_,_,_) => some (.fwd true,.pop,.stay,.push b,.stay)
  | .bit false,(_,_,_,some b) => some (.fwd false,.stay,.stay,.push b,.pop)
  | .fwd true,(some b,_,_,_) =>
    some (if b then .bit true else .back true false,.pop,.stay,.push true,.stay)
  | .fwd false,(_,_,_,some b) =>
    some (if b then .bit false else .back false false,.stay,.stay,.push true,.pop)
  | .back true b,(_,_,some m,_) =>
    some (if m then .copy true else .read true,.stay,.push b,.pop,.push b)
  | .back false b,(_,_,some m,_) =>
    some (if m then .copy false else .read false,.push b,.stay,.pop,.stay)
  | .copy true,(_,_,some b,_) => some (.back true true,.stay,.push b,.pop,.push b)
  | .copy false,(_,_,some b,_) => some (.back false true,.push b,.stay,.pop,.stay)
  | .next,(_,_,some false,_) => some (.count,.push false,.stay,.pop,.stay)
  | .count,(_,_,_,some true) => some (.count,.push true,.stay,.stay,.pop)
  | .count,(_,_,_,some false) => some (.done,.stay,.stay,.push true,.pop)
  | _,_ => none

def echoState (d : Bool) (q : EchoPC) (a t z v : Tape) : Config EchoPC :=
  if d then (q,a,t,z,v) else (q,v,t,z,a)

theorem echo_fwd (d : Bool) (x : Tape) (b : Bool) (y a t z v : Tape) :
    drive echoTable (2*x.length+1) (echoState d (.fwd d) (protect x a) t (b::protect y z) v) =
      some (echoState d (.back d false) a t (protect (x.reverse ++ b::y) z) v) := by
  induction x generalizing b y with
  | nil => cases d <;> rfl
  | cons c x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    cases d <;> exact ih c (b::y)

theorem echo_back (d : Bool) (x : Tape) (b : Bool) (a t z v : Tape) :
    drive echoTable (2*x.length+1) (echoState d (.back d b) a t (protect x z) v) =
      some (echoState d (.read d) a (if d then emitPile x (b::t) else t) z
        (emitPile x (b::v))) := by
  induction x generalizing b t v with
  | nil => cases d <;> rfl
  | cons c x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    cases d
    · exact ih true t (c::b::v)
    · exact ih true (c::b::t) (c::b::v)

theorem echo_word (d : Bool) (x a t z v : Tape) (ne : x ≠ []) :
    drive echoTable (4*x.length+2) (echoState d (.read d) (protect x a) t z v) =
      some (echoState d (.read d) a (if d then protect x t else t) z (protect x v)) := by
  have g : drive echoTable (2*x.length+1) (echoState d (.read d) (protect x a) t z v) =
      some (echoState d (.back d false) a t (protect x.reverse z) v) := by
    cases x with
    | nil => contradiction
    | cons b x =>
      rw [List.reverse_cons,List.length_cons,
        show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
      cases d
      · exact echo_fwd false x b [] a t z v
      · exact echo_fwd true x b [] a t z v
  have e (u : Tape) : emitPile x.reverse (false::u) = protect x u := by
    simpa only [List.reverse_reverse,List.append_nil] using emit_pile x.reverse [] u
  have h := echo_back d x.reverse false a t z v
  rw [List.length_reverse,e,e] at h
  rw [show 4*x.length+2 = 2*x.length+1+(2*x.length+1) by omega,drive_join echoTable g]
  exact h

#print axioms echo_fwd
#print axioms echo_back
#print axioms echo_word
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
