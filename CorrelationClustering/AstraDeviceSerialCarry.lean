import CorrelationClustering.AstraDeviceSerialWord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- The carry transition uses the three steps per digit of Opus 5.5's
   IncW loop with the project's ripple semantics and an arbitrary tail. -/
theorem serial_carry (m : Option Bool) (c : Bool) (x y a t z v : Tape) :
    drive scanSerial (3*x.length+1) (.plus m c,a,t,protect x z,protect y v) =
      some (m.elim .seed SerialPC.save,a,t,z,protect ((ripple true c x).reverse ++ y) v) := by
  induction x generalizing c y with
  | nil => rfl
  | cons b x ih =>
    rw [ripple,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih _ ((b ^^ c)::y)

def serialMask (m : Option Bool) (z : Tape) := m.elim z (fun b => true::b::z)

theorem serial_roll (m : Option Bool) (w i : ℕ) (a t z v : Tape) :
    drive scanSerial (6*w+4+(if m.isSome then 2 else 0))
      (.roll m,a,t,protect (Bits.field w i) z,v) =
      some (.rows,a,t,protect (Bits.field w (i+1)) (serialMask m z),v) := by
  have g := serial_carry m true (Bits.field w i) [] a t z v
  rw [ripple_inc,field_length,List.append_nil] at g
  have h := serial_back none (Bits.field w (i+1)).reverse [] a t (serialMask m z) v
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,field_length] at h
  rw [show 6*w+4+(if m.isSome then 2 else 0) =
    (3*w+1+((3*w+1+1)+(if m.isSome then 2 else 0)))+1 by omega]
  apply (drive_join scanSerial g _).trans
  cases m <;> exact h

theorem serial_clear (x a t z v : Tape) :
    drive scanSerial (2*x.length+1) (.clear,a,t,protect x z,v) =
      some (.done,a,t,z,v) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih

#print axioms serial_carry
#print axioms serial_roll
#print axioms serial_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
