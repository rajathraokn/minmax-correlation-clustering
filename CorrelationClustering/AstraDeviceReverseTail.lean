import CorrelationClustering.AstraDeviceChildFromWords

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Adapted from the Claude Code Opus 5.5 xhigh loop invariant and three-state machine. -/

inductive ReverseTailPC where
  | start | loop | mark
  deriving Fintype, DecidableEq

def reverseTail : Table ReverseTailPC
  | .start,_ => some (.loop,.push false,.stay,.stay,.stay)
  | .loop,(_,_,none,_) => none
  | .loop,(_,_,some b,_) => some (.mark,.push b,.stay,.pop,.stay)
  | .mark,_ => some (.loop,.push true,.stay,.stay,.stay)

theorem reverse_tail_loop (a t z v l : Tape) :
    drive reverseTail (2*z.length) (.loop,protect l a,t,z,v) =
      some (.loop,protect (z.reverse ++ l) a,t,[],v) := by
  induction z generalizing l with
  | nil => rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(z.length+1) = 2*z.length+1+1 by omega]
    exact ih (b::l)

theorem reverse_tail (a t z v : Tape) :
    Stops reverseTail (.start,a,t,z,v) (.loop,protect z.reverse a,t,[],v) (2*z.length+1) := by
  have h := reverse_tail_loop a t z v []
  rw [List.append_nil] at h
  exact ⟨h,rfl⟩

#print axioms reverse_tail_loop
#print axioms reverse_tail
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
