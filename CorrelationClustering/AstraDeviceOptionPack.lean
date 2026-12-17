import CorrelationClustering.AstraDeviceOptPackRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def optionWords (p : Fin n → Option (Fin n)) (xs : List (Fin n)) :=
  xs.map fun x => (wordBits (p x)).reverse

theorem option_flat (p : Fin n → Option (Fin n)) (xs : List (Fin n)) (v : Tape) :
    optionStream p xs v = opackFlat (optionWords p xs) [] ++ v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [optionStream,ih]
    simp only [optionWords,List.map_cons,opackFlat,protect,List.append_assoc]

theorem option_sizes (p : Fin n → Option (Fin n)) (xs : List (Fin n)) :
    opackSum (optionWords p xs) = xs.length * labelWidth n ∧
      (xs ≠ [] → opackWidth (optionWords p xs) = labelWidth n) := by
  induction xs with
  | nil => simp [optionWords,opackSum]
  | cons x xs ih =>
    have h := ih.1
    simp only [optionWords,wordBits] at h
    unfold optionWords
    simp only [List.map_cons,opackSum,opackWidth,List.length_reverse,wordBits,
      field_length,h,List.length_cons,Nat.succ_mul]
    exact ⟨Nat.add_comm _ _,fun _ => trivial⟩

def packTime (n : ℕ) (z : Tape) :=
  7 + 5*n + 4*(n*labelWidth n) + 3*z.length + 4*labelWidth n

theorem option_pack (hn : 0 < n) (p : Fin n → Option (Fin n)) (z a t v : Tape) :
    Stops optPack (.s0,opackMarked (optionWords p (List.finRange n)) (protect z.reverse a),t,[],v)
      (.fin,a,t,protect (optionFeed p z) [],v) (packTime n z) := by
  obtain ⟨sum,width⟩ := option_sizes p (List.finRange n)
  have ne : List.finRange n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_finRange,List.length_nil] at this
    omega
  have h := opt_pack_run (optionWords p (List.finRange n)) z a t v
  have len : (optionWords p (List.finRange n)).length = n := by simp [optionWords]
  rw [width ne,sum,len,List.length_finRange] at h
  rw [optionFeed,option_flat,List.reverse_append,List.reverse_reverse]
  simp only [touchHeader,heavyWidth,List.append_assoc,List.cons_append]
  exact h

theorem option_charge (hn : 0 < n) (S : Finset (Fin n)) (prev : RetainTable n) (z : Tape)
    (len : prev.length ≤ n) :
    packTime n (childTail S prev z)+1 ≤ 4*passBudget n + 3*z.length := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have c := child_tail_size S prev z len hn
  have q : 8+5*n+4*(n*labelWidth n)+4*labelWidth n ≤ passBudget n := by
    nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^2)]
  unfold packTime
  omega

#print axioms option_flat
#print axioms option_sizes
#print axioms option_pack
#print axioms option_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
