import CorrelationClustering.AstraDeviceScaleBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def radiusBit (d : ℕ) (q : RadiusQuery) := (test q.1 q.2 d).1.1

inductive PolarPC where
  | read | flip | prefix | copy | done
  deriving Fintype

/-- Apply the polarity of each request, then put the saved center IDs back on top. -/
def polarTable : Table PolarPC
  | .read,(_,_,some true,_) => some (.flip,.stay,.stay,.pop,.stay)
  | .flip,(_,_,some p,some b) => some (.read,.push (p ^^ b),.stay,.pop,.pop)
  | .read,(_,_,some false,_) => some (.prefix,.stay,.stay,.pop,.stay)
  | .prefix,(_,some true,_,_) => some (.copy,.stay,.pop,.stay,.stay)
  | .copy,(_,some b,_,_) => some (.prefix,.push b,.pop,.stay,.stay)
  | .prefix,(_,some false,_,_) => some (.done,.stay,.pop,.stay,.stay)
  | _,_ => none

theorem polar_bits (qs : List RadiusQuery) (d : ℕ) (a t z v : Tape) :
    drive polarTable (2*qs.length+1)
      (.read,a,t,protect (qs.map radiusSign) z,(qs.map fun q => radiusRaw q d) ++ v) =
      some (.prefix,(qs.map (radiusBit d)).reverse ++ a,t,z,v) := by
  induction qs generalizing a with
  | nil => rfl
  | cons q qs ih =>
    rw [List.length_cons,show 2*(qs.length+1)+1 = 2*qs.length+1+1+1 by omega]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    have h := ih ((radiusSign q ^^ radiusRaw q d)::a)
    rw [show radiusBit d q = (radiusSign q ^^ radiusRaw q d) from (radius_answer q d).symm]
    exact h

theorem polar_prefix (x a t z v : Tape) :
    drive polarTable (2*x.length+1) (.prefix,a,protect x t,z,v) =
      some (.done,x.reverse ++ a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::a)

def radiiTable := seqTable subTable polarTable (fun _ => .read)

def radiiInput (qs : List RadiusQuery) (d : ℕ) (x a t z v : Tape) : Four Tape :=
  (radiusRecords qs a,unary d ++ false::protect x.reverse t,
    protect (qs.map radiusSign).reverse z,v)

def radiiTime (qs : List RadiusQuery) (d l : ℕ) :=
  radiusWork d qs+(d+2)+1+(2*qs.length+1+(2*l+1))

theorem radii_run (qs : List RadiusQuery) (d : ℕ) (x a t z v : Tape) :
    Stops radiiTable (.inl .next,radiiInput qs d x a t z v)
      (.inr .done,x ++ ((qs.map (radiusBit d)) ++ a),t,z,v) (radiiTime qs d x.length) := by
  have g := radius_batch qs d a (protect x.reverse t) (protect (qs.map radiusSign).reverse z) v
  have h := polar_bits qs.reverse d a (protect x.reverse t) z v
  simp only [List.length_reverse,List.map_reverse,List.reverse_reverse] at h
  have f := polar_prefix x.reverse ((qs.map (radiusBit d)) ++ a) t z v
  rw [List.length_reverse,List.reverse_reverse] at f
  exact seq_stops (q := polarTable) (fun _ => .read) g
    ⟨(drive_join polarTable h _).trans f,rfl⟩

#print axioms polar_bits
#print axioms polar_prefix
#print axioms radii_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
