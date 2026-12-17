import CorrelationClustering.AstraDeviceHalves

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive BinaryPC where
  | outer | read (odd : Bool) | restore | emit | tag | done
  deriving Fintype

def writeBinary : Table BinaryPC
  | .outer,(_,some true,_,_) => some (.read false,.stay,.stay,.stay,.stay)
  | .outer,(_,some false,_,_) => some (.emit,.stay,.stay,.stay,.stay)
  | .read b,(_,some true,_,_) => some (.read (!b),.stay,.pop,if b then .push true else .stay,.stay)
  | .read b,(_,some false,_,_) => some (.restore,.stay,.stay,.stay,.push b)
  | .restore,(_,_,some true,_) => some (.restore,.stay,.push true,.pop,.stay)
  | .restore,(_,_,none,_) => some (.outer,.stay,.stay,.stay,.stay)
  | .emit,(_,_,_,some b) => some (.tag,.stay,.push b,.stay,.pop)
  | .tag,_ => some (.emit,.stay,.push true,.stay,.stay)
  | .emit,(_,_,_,none) => some (.done,.stay,.stay,.stay,.stay)
  | _,_ => none

theorem binary_pairs (k : ℕ) (a t z v : Tape) :
    drive writeBinary (2*k) (.read false,a,unary (2*k) ++ t,z,v) =
      some (.read false,a,t,unary k ++ z,v) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [halves_unary_two,halves_unary_snoc,show 2*(k+1) = 2*k+1+1 by omega]
    exact ih (true::z)

theorem binary_digit (x : ℕ) (a v : Tape) :
    drive writeBinary (x+1) (.read false,a,unary x ++ [false],[],v) =
      some (.restore,a,[false],unary (x/2),decide (x%2 = 1)::v) := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k, x = 2*k ∨ x = 2*k+1 := ⟨x/2,by omega⟩
  · have h := binary_pairs k a [false] [] v
    rw [List.append_nil] at h
    rw [drive_join _ h,show 2*k/2 = k by omega,show 2*k%2 = 0 by omega]
    rfl
  · have h := binary_pairs k a [true,false] [] v
    rw [List.append_nil] at h
    rw [halves_unary_snoc,show 2*k+1+1 = 2*k+2 by omega,drive_join _ h,
      show (2*k+1)/2 = k by omega,show (2*k+1)%2 = 1 by omega]
    rfl

theorem binary_restore (k : ℕ) (a t v : Tape) :
    drive writeBinary (k+1) (.restore,a,t,unary k,v) =
      some (.outer,a,unary k ++ t,[],v) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [halves_unary_snoc]
    exact ih (true::t)

theorem binary_digits (x : ℕ) (a v : Tape) :
    ∃ i ≤ 9*x+1, drive writeBinary i (.outer,a,unary x ++ [false],[],v) =
      some (.emit,a,[false],[],(Bits.field x.size x).reverse ++ v) := by
  induction x using Nat.strong_induction_on generalizing v with
  | h x ih =>
    rcases Nat.eq_zero_or_pos x with rfl|hx
    · rw [Nat.size_zero]
      exact ⟨1,by omega,rfl⟩
    obtain ⟨i,hi,h⟩ := ih (x/2) (by omega) (decide (x%2=1)::v)
    have begin : drive writeBinary 1 (.outer,a,unary x ++ [false],[],v) =
        some (.read false,a,unary x ++ [false],[],v) := by cases x <;> first | rfl | omega
    refine ⟨1+(x+1+(x/2+1+i)),by omega,?_⟩
    rw [drive_join _ begin,drive_join _ (binary_digit x a v),
      drive_join _ (binary_restore (x/2) a [false] _),size_half x hx,
      Bits.field,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact h

theorem binary_emit (x y a : Tape) :
    drive writeBinary (2*x.length+1) (.emit,a,protect y [],[],x) =
      some (.done,a,protect (x.reverse ++ y) [],[],[]) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih (b::y)

theorem binary_run (x : ℕ) (a : Tape) :
    ∃ i ≤ 20*(x+1), Stops writeBinary (.outer,a,unary x ++ [false],[],[])
      (.done,a,scaleTape x,[],[]) i := by
  obtain ⟨i,hi,h⟩ := binary_digits x a []
  have e := binary_emit (Bits.field x.size x).reverse [] a
  rw [List.append_nil] at h
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,field_length] at e
  have l : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨i+(2*x.size+1),by omega,?_,rfl⟩
  rw [drive_join _ h]
  exact e

#print axioms binary_pairs
#print axioms binary_digit
#print axioms binary_restore
#print axioms binary_digits
#print axioms binary_emit
#print axioms binary_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
