import CorrelationClustering.AstraDeviceEchoWord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def echoLine : List (Fin n) → Tape → Tape
  | [],t => t
  | c::cs,t => protect (wordBits (some c)) (echoLine cs t)

def echoPass (n c : ℕ) := c*(4*labelWidth n+2)

theorem echo_out (cs : List (Fin n)) (a t z v : Tape) :
    drive echoTable (echoPass n cs.length) (.read true,writtenIds cs a,t,z,v) =
      some (.read true,a,echoLine cs t,z,echoLine cs v) := by
  induction cs generalizing a with
  | nil => simp [drive,echoPass,writtenIds,echoLine]
  | cons c cs ih =>
    let x := wordBits (some c)
    have len : x.length = labelWidth n := field_length _ _
    have ne : x ≠ [] := List.ne_nil_of_length_pos (len.symm ▸ labelWidth_pos n)
    have h := echo_word true x a (echoLine cs t) z (echoLine cs v) ne
    rw [len] at h
    rw [writtenIds,List.length_cons,show echoPass n (cs.length+1) =
      echoPass n cs.length+(4*labelWidth n+2) from Nat.succ_mul ..,
      drive_join echoTable (ih (protect x a))]
    exact h

theorem echo_in (cs : List (Fin n)) (a t z v : Tape) :
    drive echoTable (echoPass n cs.length) (.read false,a,t,z,echoLine cs v) =
      some (.read false,writtenIds cs a,t,z,v) := by
  induction cs generalizing a with
  | nil => simp [drive,echoPass,writtenIds,echoLine]
  | cons c cs ih =>
    let x := wordBits (some c)
    have len : x.length = labelWidth n := field_length _ _
    have ne : x ≠ [] := List.ne_nil_of_length_pos (len.symm ▸ labelWidth_pos n)
    have h := echo_word false x (echoLine cs v) t z a ne
    rw [len] at h
    rw [List.length_cons,show echoPass n (cs.length+1) =
      4*labelWidth n+2+echoPass n cs.length by unfold echoPass; rw [Nat.succ_mul,add_comm]]
    exact (drive_join echoTable h _).trans (ih (protect x a))

def echoRows (cs : List (Fin n)) : ℕ → Tape → Tape
  | 0,t => t
  | k+1,t => echoLine cs (echoRows cs k t)

theorem echo_rows (cs : List (Fin n)) (k : ℕ) (a t z v : Tape) :
    drive echoTable (k*(2*echoPass n cs.length+4))
      (.next,writtenIds cs (false::a),t,unary k ++ z,v) =
      some (.next,writtenIds cs (false::a),echoRows cs k t,z,unary k ++ v) := by
  induction k generalizing t v with
  | zero => rw [zero_mul]; rfl
  | succ k ih =>
    have e (u : Tape) : echoRows cs k (echoLine cs u) = echoLine cs (echoRows cs k u) := by
      clear ih
      induction k with
      | zero => rfl
      | succ k hk => simp only [echoRows,hk]
    let p := echoPass n cs.length
    have g := echo_out cs (false::a) t (unary k ++ z) (false::true::v)
    have h := echo_in cs (false::a) (echoLine cs t) (unary k ++ z) (false::true::v)
    have r := ih (echoLine cs t) (true::v)
    rw [e,show unary k ++ true::v = unary (k+1) ++ v by
      rw [show unary (k+1) = unary k ++ [true] from List.replicate_add ..,
        List.append_assoc,List.singleton_append]] at r
    rw [show (k+1)*(2*p+4) = p+((p+(k*(2*p+4)+1))+1)+1+1 by rw [Nat.succ_mul]; omega]
    exact (drive_join echoTable g _).trans ((drive_join echoTable h _).trans r)

#print axioms echo_out
#print axioms echo_in
#print axioms echo_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
