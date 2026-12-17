import CorrelationClustering.AstraDeviceDepthProbed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- The delayed-marker transfers adapt Claude Code Opus 5.5's Rep4 loops.
   A nonempty first frame distinguishes another ID from the end marker. -/
inductive BookPC where
  | start | root | zeros | tag | read | fwd | bit | back (b : Bool) | copy | mark | done
  deriving Fintype

def buildBook : Table BookPC
  | .start,_ => some (.root,.stay,.push false,.stay,.stay)
  | .root,_ => some (.zeros,.stay,.push false,.stay,.stay)
  | .zeros,(_,_,some false,_) => some (.tag,.stay,.push false,.pop,.stay)
  | .tag,_ => some (.zeros,.stay,.push true,.stay,.stay)
  | .zeros,(_,_,some true,_) => some (.read,.stay,.push true,.pop,.stay)
  | .read,(some false,_,_,_) => some (.done,.pop,.stay,.stay,.stay)
  | .read,(some true,_,_,_) => some (.bit,.pop,.stay,.push false,.stay)
  | .bit,(some b,_,_,_) => some (.fwd,.pop,.stay,.push b,.stay)
  | .fwd,(some true,_,_,_) => some (.bit,.pop,.stay,.push true,.stay)
  | .fwd,(some false,_,_,_) => some (.back false,.pop,.stay,.push true,.stay)
  | .back b,(_,_,some true,_) => some (.copy,.stay,.push b,.pop,.stay)
  | .back b,(_,_,some false,_) => some (.mark,.stay,.push b,.pop,.stay)
  | .copy,(_,_,some b,_) => some (.back true,.stay,.push b,.pop,.stay)
  | .mark,_ => some (.read,.stay,.push true,.stay,.stay)
  | _,_ => none

theorem book_fwd (x : Tape) (b : Bool) (y a t z v : Tape) :
    drive buildBook (2*x.length+1) (.fwd,protect x a,t,b::protect y z,v) =
      some (.back false,a,t,protect (x.reverse ++ b::y) z,v) := by
  induction x generalizing b y with
  | nil => rfl
  | cons c x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih c (b::y)

theorem book_back (x : Tape) (b : Bool) (a t z v : Tape) :
    drive buildBook (2*x.length+2) (.back b,a,t,protect x z,v) =
      some (.read,a,true::emitPile x (b::t),z,v) := by
  induction x generalizing b t with
  | nil => rfl
  | cons c x ih =>
    rw [List.length_cons,show 2*(x.length+1)+2 = 2*x.length+2+1+1 by omega]
    exact ih true (c::b::t)

theorem book_word (x a t z v : Tape) (ne : x ≠ []) :
    drive buildBook (4*x.length+3) (.read,protect x a,t,z,v) =
      some (.read,a,true::protect x t,z,v) := by
  have g : drive buildBook (2*x.length+1) (.read,protect x a,t,z,v) =
      some (.back false,a,t,protect x.reverse z,v) := by
    cases x with
    | nil => contradiction
    | cons b x =>
      rw [List.reverse_cons,List.length_cons,
        show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
      exact book_fwd x b [] a t z v
  have h := book_back x.reverse false a t z v
  rw [List.length_reverse,show emitPile x.reverse (false::t) = protect x t by
    simpa only [List.reverse_reverse,List.append_nil] using emit_pile x.reverse [] t] at h
  rw [show 4*x.length+3 = 2*x.length+1+(2*x.length+2) by omega,drive_join buildBook g]
  exact h

theorem book_ids (cs : List (Fin n)) (a t z v : Tape) :
    let ws := cs.map fun c => wordBits (some c)
    drive buildBook (cs.length*(4*labelWidth n+3)) (.read,writtenIds cs a,t,z,v) =
      some (.read,a,pickBook ws ++ t,z,v) := by
  induction cs generalizing a with
  | nil => simp [drive,writtenIds,pickBook]
  | cons c cs ih =>
    let x := wordBits (some c)
    have len : x.length = labelWidth n := field_length _ _
    have ne : x ≠ [] := List.ne_nil_of_length_pos (len.symm ▸ labelWidth_pos n)
    dsimp only at ih ⊢
    rw [writtenIds,List.length_cons,Nat.succ_mul,drive_join buildBook (ih (protect x a))]
    have h := book_word x a (pickBook (cs.map fun c => wordBits (some c)) ++ t) z v ne
    rw [len] at h
    simp only [List.map_cons,pickBook,List.cons_append,List.append_assoc]
    simpa only [x,protect,List.append_nil,List.append_assoc] using h

#print axioms book_fwd
#print axioms book_back
#print axioms book_word
#print axioms book_ids
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
