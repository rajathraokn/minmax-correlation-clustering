import CorrelationClustering.AstraDeviceDepthMatrixFeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Claude Code Opus 5.5 xhigh supplied the control table and loop invariant. Codex adapted them to Device with wrapBits. -/

inductive NestPC where
  | start | rd (m : Bool) | p1 (m u : Bool) | p2 (m u : Bool) | p3 (m u : Bool)
  | f1 | f2 | done
  deriving Fintype

def nestNext : Bool → Bool → NestPC
  | true,true => .rd false
  | true,false => .f1
  | false,_ => .rd true

def nestWord : Table NestPC
  | .start,_ => some (.rd true,.stay,.push false,.stay,.stay)
  | .rd m,(_,_,some u,_) => some (.p1 m u,.stay,.push true,.pop,.stay)
  | .p1 m u,_ => some (.p2 m u,.stay,.push true,.stay,.stay)
  | .p2 m u,_ => some (.p3 m u,.stay,.push u,.stay,.stay)
  | .p3 m u,_ => some (nestNext m u,.stay,.push true,.stay,.stay)
  | .f1,_ => some (.f2,.stay,.push false,.stay,.stay)
  | .f2,_ => some (.done,.stay,.push true,.stay,.stay)
  | _,_ => none

theorem nest_loop (x y a t z v : Tape) :
    drive nestWord (8*x.length+6) (.rd true,a,protect y t,protect x z,v) =
      some (.done,a,protect (false::wrapBits (protect x []) y) t,z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [show protect (b::x) [] = [true,b] ++ protect x [] from rfl,wrap_append,
      List.length_cons,show 8*(x.length+1)+6 = 8*x.length+6+1+1+1+1+1+1+1+1 by omega]
    exact ih (b::true::true::true::y)

theorem nest_word (x a t z v : Tape) :
    Stops nestWord (.start,a,t,protect x z,v)
      (.done,a,protect (protect (protect x []) []).reverse t,z,v) (8*x.length+7) := by
  have h := nest_loop x [] a t z v
  rw [peel_reverse,List.append_nil] at h
  exact ⟨h,rfl⟩

#print axioms nest_loop
#print axioms nest_word
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
