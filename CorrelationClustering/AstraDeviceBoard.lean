import CorrelationClustering.AstraDeviceDepthMatrixFeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive BoardPC where
  | start | mask | mb | mt | count | ct | load | lb | lt | back | bb | bt
  | fence | read | bit | t1 | t2 | t3 | finish | done
  deriving Fintype

def board : Table BoardPC
  | .start,_ => some (.mask,.stay,.stay,.stay,.push false)
  | .mask,(some true,_,_,_) => some (.mb,.pop,.stay,.push true,.stay)
  | .mb,(some b,_,_,_) => some (.mt,.pop,.stay,.stay,.push b)
  | .mt,_ => some (.mask,.stay,.stay,.stay,.push true)
  | .mask,(some false,_,_,_) => some (.count,.stay,.stay,.stay,.push false)
  | .count,(_,_,some true,_) => some (.ct,.push true,.stay,.pop,.stay)
  | .ct,_ => some (.count,.push true,.stay,.stay,.stay)
  | .count,(_,_,none,_) => some (.load,.stay,.stay,.push false,.stay)
  | .load,(_,some true,_,_) => some (.lb,.stay,.pop,.stay,.stay)
  | .lb,(_,some b,_,_) => some (.lt,.stay,.pop,.stay,.push b)
  | .lt,_ => some (.load,.stay,.stay,.stay,.push true)
  | .load,(_,some false,_,_) => some (.back,.stay,.pop,.stay,.stay)
  | .back,(_,_,_,some true) => some (.bb,.stay,.stay,.stay,.pop)
  | .bb,(_,_,_,some b) => some (.bt,.stay,.stay,.push b,.pop)
  | .bt,_ => some (.back,.stay,.stay,.push true,.stay)
  | .back,(_,_,_,some false) => some (.fence,.stay,.stay,.push false,.pop)
  | .fence,_ => some (.read,.stay,.stay,.push true,.stay)
  | .read,(_,_,_,some true) => some (.bit,.stay,.stay,.stay,.pop)
  | .bit,(_,_,_,some b) => some (.t1,.stay,.stay,.push b,.pop)
  | .t1,_ => some (.t2,.stay,.stay,.push true,.stay)
  | .t2,_ => some (.t3,.stay,.stay,.push true,.stay)
  | .t3,_ => some (.read,.stay,.stay,.push true,.stay)
  | .read,(_,_,_,some false) => some (.finish,.stay,.stay,.push false,.pop)
  | .finish,_ => some (.done,.stay,.stay,.push true,.stay)
  | _,_ => none

theorem board_mask (x y t v : Tape) (k : ℕ) :
    drive board (3*x.length+1) (.mask,protect x [],t,unary k,protect y v) =
      some (.count,protect [] [],t,unary (x.length+k),protect [] (protect (x.reverse++y) v)) := by
  induction x generalizing y k with
  | nil => rw [List.length_nil,Nat.zero_add k]; rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega,
      show x.length+1+k = x.length+(k+1) by omega]
    exact ih (b::y) (k+1)

theorem board_count (k m : ℕ) (t v : Tape) :
    drive board (2*k+1) (.count,protect (unary m) [],t,unary k,v) =
      some (.load,protect (unary (k+m)) [],t,protect [] [],v) := by
  induction k generalizing m with
  | zero => rw [Nat.zero_add m]; rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,show k+1+m = k+(m+1) by omega]
    exact ih (m+1)

theorem board_load (x y a t z v : Tape) :
    drive board (3*x.length+1) (.load,a,protect x t,z,protect y v) =
      some (.back,a,t,z,protect (x.reverse++y) v) ∧
    drive board (3*x.length+1) (.back,a,t,protect y z,protect x v) =
      some (.fence,a,t,false::protect (x.reverse++y) z,v) := by
  induction x generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

theorem board_read (x y a t w v : Tape) :
    Stops board (.read,a,t,protect (protect y w) [],protect x v)
      (.done,a,t,protect (false::protect (x.reverse++y) w) [],v) (5*x.length+2) := by
  induction x generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 5*(x.length+1)+2 = 5*x.length+2+1+1+1+1+1 by omega]
    exact ih (b::y)

theorem board_run (U : Finset (Fin n)) (w t v : Tape) :
    Stops board (.start,protect (packedMask U) [],protect w t,[],v)
      (.done,protect (unary n) [],t,protect (childBuffer U w) [],v)
      (10*n+6*w.length+8) := by
  let x := packedMask U
  let a := protect (unary n) []
  have len : x.length = n := by simp [x,packedMask]
  have h := board_mask x [] (protect w t) v 0
  have g := board_count n 0 (protect w t) (protect [] (protect x.reverse v))
  have r := (board_load w [] a t (protect [] []) (protect x.reverse v)).1
  have s := (board_load w.reverse [] a t [] (protect x.reverse v)).2
  have u := board_read x.reverse [] a t w v
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,len,Nat.add_zero] at h g r s u
  refine ⟨?_,rfl⟩
  rw [show 10*n+6*w.length+8 =
    3*n+1+(2*n+1+(3*w.length+1+(3*w.length+1+(5*n+2+1))))+1 by omega,drive]
  change drive board _ (.mask,protect x [],protect w t,unary 0,protect [] v) = _
  rw [drive_join _ h]
  change drive board _ (.count,protect (unary 0) [],_,_,_) = _
  rw [drive_join _ g,drive_join _ r,drive_join _ s]
  exact u.1

theorem suffix_charge (hn : 0 < n) (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (z : Tape) :
    let w := layerSuffix S U p z
    let h := (optionFeed p z).length
    2*z.length+passBudget n+packTime n z+10*n+3*h+8+1+(10*n+6*w.length+8)+1+
      (10*(childBuffer U w).length+12)+1 ≤ 2*passBudget n+24*z.length := by
  intro w h
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have l : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have cap : 42*(n*labelWidth n)+140*n+42*labelWidth n+116 ≤ passBudget n := by
    nlinarith [Nat.mul_le_mul_left n l,Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have wh : w.length = 3*n+1+h := hit_suffix_length S U _
  have hh : h = n*(2*labelWidth n+1)+(n+(2*labelWidth n+z.length+1+1)) := by
    have := layer_suffix S U p z
    change w.length = _ at this
    omega
  rw [childBuffer,List.length_cons,protect_length,show (packedMask U).length = n by simp [packedMask]]
  unfold packTime
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm n 2] at hh
  omega

#print axioms board_mask
#print axioms board_count
#print axioms board_load
#print axioms board_read
#print axioms board_run
#print axioms suffix_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
