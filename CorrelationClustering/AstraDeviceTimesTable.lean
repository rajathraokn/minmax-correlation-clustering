import CorrelationClustering.AstraDeviceHalves

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive TimesPC where
  | outer | copy | back | emit | done
  deriving Fintype

def timesTable : Table TimesPC
  | .outer,(_,some true,_,_) => some (.copy,.stay,.pop,.stay,.stay)
  | .outer,(_,some false,_,_) => some (.emit,.stay,.stay,.stay,.stay)
  | .copy,(some true,_,_,_) => some (.copy,.pop,.stay,.push true,.push true)
  | .copy,(some false,_,_,_) => some (.back,.stay,.stay,.stay,.stay)
  | .back,(_,_,some true,_) => some (.back,.push true,.stay,.pop,.stay)
  | .back,(_,_,none,_) => some (.outer,.stay,.stay,.stay,.stay)
  | .emit,(_,_,_,some true) => some (.emit,.stay,.push true,.stay,.pop)
  | .emit,(_,_,_,none) => some (.done,.stay,.stay,.stay,.stay)
  | _,_ => none

theorem times_copy (k : ℕ) (a t z v : Tape) :
    drive timesTable (k+1) (.copy,unary k ++ false::a,t,z,v) =
      some (.back,false::a,t,unary k ++ z,unary k ++ v) := by
  induction k generalizing z v with
  | zero => rfl
  | succ k ih =>
    rw [halves_unary_snoc k z,halves_unary_snoc k v]
    exact ih (true::z) (true::v)

theorem times_restore (k : ℕ) (a t v : Tape) :
    drive timesTable (k+1) (.back,a,t,unary k,v) = some (.outer,unary k ++ a,t,[],v) ∧
    drive timesTable (k+1) (.emit,a,t,[],unary k) = some (.done,a,unary k ++ t,[],[]) := by
  induction k generalizing a t with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [halves_unary_snoc k a,halves_unary_snoc k t]
    exact ⟨(ih (true::a) t).1,(ih a (true::t)).2⟩

theorem times_loop (k x : ℕ) (a : Tape) (m : ℕ) :
    drive timesTable ((2*k+3)*x+1)
      (.outer,unary k ++ false::a,unary x ++ [false],[],unary m) =
      some (.emit,unary k ++ false::a,[false],[],unary (k*x+m)) := by
  induction x generalizing m with
  | zero => simp only [Nat.mul_zero,Nat.zero_add]; rfl
  | succ x ih =>
    let t := unary x ++ [false]
    have h := times_copy k a t [] (unary m)
    rw [List.append_nil,show unary k ++ unary m = unary (k+m) from (List.replicate_add ..).symm] at h
    rw [Nat.mul_succ,Nat.mul_succ,add_assoc (k*x),
      show (2*k+3)*x+(2*k+3)+1 = (k+1+(k+1+((2*k+3)*x+1)))+1 by omega,drive]
    change drive timesTable _ (.copy,unary k ++ false::a,t,[],unary m) = _
    rw [drive_join _ h,drive_join _ (times_restore k (false::a) t (unary (k+m))).1]
    exact ih (k+m)

theorem times_run (k x : ℕ) (a : Tape) :
    ∃ i ≤ 8*(k*x+x+1), Stops timesTable (.outer,unary k ++ false::a,unary x ++ [false],[],[])
      (.done,unary k ++ false::a,unary (k*x) ++ [false],[],[]) i := by
  refine ⟨(2*k+3)*x+1+(k*x+1),by rw [Nat.add_mul,Nat.mul_assoc]; omega,?_,rfl⟩
  have h := times_loop k x a 0
  rw [Nat.add_zero,show unary 0 = [] by rfl] at h
  rw [drive_join _ h]
  exact (times_restore (k*x) _ _ []).2

#print axioms times_copy
#print axioms times_restore
#print axioms times_loop
#print axioms times_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
