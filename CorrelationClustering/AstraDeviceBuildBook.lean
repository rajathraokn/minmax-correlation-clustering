import CorrelationClustering.AstraDeviceBookWord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem book_zeros (w m : ℕ) (a t z v : Tape) :
    drive buildBook (2*w+1)
      (.zeros,a,protect (blanks m) t,blanks w ++ true::z,v) =
      some (.read,a,true::protect (blanks (m+w)) t,z,v) := by
  induction w generalizing m with
  | zero => rfl
  | succ w ih =>
    rw [show 2*(w+1)+1 = 2*w+1+1+1 by omega,show m+(w+1) = m+1+w by omega]
    simp only [blanks,List.replicate_succ,List.cons_append]
    exact ih (m+1)

theorem book_append (xs ys : List Tape) :
    pickBook (xs++ys) = pickBook xs ++ pickBook ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,pickBook,ih,List.append_assoc]

def bookTime (n c : ℕ) := 2*labelWidth n+3+c*(4*labelWidth n+3)+1

theorem build_book (cs : List (Fin n)) (a t z v : Tape) :
    Stops buildBook (.start,writtenIds cs (false::a),t,blanks (labelWidth n) ++ true::z,v)
      (.done,a,pickBook (centerBook cs) ++ false::t,z,v) (bookTime n cs.length) := by
  let x := wordBits (n := n) none
  let u := writtenIds cs (false::a)
  have zero : drive buildBook (2*labelWidth n+3) (.start,u,t,blanks (labelWidth n) ++ true::z,v) =
      some (.read,u,true::protect x (false::t),z,v) := by
    have h := book_zeros (labelWidth n) 0 u (false::t) z v
    rw [zero_add] at h
    rw [show x = blanks (labelWidth n) from default_zero _]
    exact h
  have g := book_ids cs (false::a) (true::protect x (false::t)) z v
  unfold Stops
  unfold u at zero
  rw [bookTime,Nat.add_assoc,drive_join buildBook zero,drive_join buildBook g]
  rw [centerBook,book_append,List.append_assoc]
  have e : pickBook [x] ++ false::t = true::protect x (false::t) := by
    simp [pickBook,protect]
  rw [show wordBits (n := n) none = x from rfl,e]
  exact ⟨rfl,rfl⟩

def bookMachine := seqTable halves buildBook (fun _ => .start)

def bookInput (cs : List (Fin n)) (a t z v : Tape) : Four Tape :=
  (unary n ++ false::writtenIds cs (false::a),t,true::z,v)

theorem book_machine (cs : List (Fin n)) (a t z v : Tape) :
    ∃ i ≤ 12*(n+2)+1+bookTime n cs.length,
      Stops bookMachine (.inl .start,bookInput cs a t z v)
        (.inr .done,a,pickBook (centerBook cs) ++ false::t,z,v) i := by
  obtain ⟨i,hi,h⟩ := halves_correct n (writtenIds cs (false::a)) t (true::z) v
  have run := seq_stops (q := buildBook) (fun _ => .start) h (build_book cs a t z v)
  exact ⟨_,by omega,run⟩

#print axioms book_zeros
#print axioms book_append
#print axioms build_book
#print axioms book_machine
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
