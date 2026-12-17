import CorrelationClustering.AstraDeviceMirror

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem strict_list (xs : List ℚ) (d : ℕ) (a t z v : Tape) :
    let s := unary d ++ (false::t)
    drive subTable (ratioWork d xs) (.next,strictRecords xs a,s,z,v) =
      some (.next,a,s,z,(xs.map fun x => strictAnswer x d) ++ v) := by
  intro s
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [show ratioWork d (x::xs) = ratioWork d xs + subtractCost d (digits x) by
      simp [ratioWork,Nat.add_comm],strictRecords,drive_join _ (ih _)]
    exact strict_record x d a t z _

#print axioms strict_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem strict_batch (xs : List ℚ) (d : ℕ) (a t z v : Tape) :
    Stops subTable (.next,strictRecords xs (false::a),unary d ++ (false::t),z,v)
      (.done,a,t,z,(xs.map fun x => strictAnswer x d) ++ v) (ratioCost d xs) := by
  have clear (k : ℕ) (w : Tape) : Stops subTable (.erase,a,unary k ++ (false::t),z,w)
      (.done,a,t,z,w) (k+1) := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih => exact ⟨ih.1,rfl⟩
  refine stops_after (strict_list xs d (false::a) t z v) ?_
  exact ⟨(clear d _).1,rfl⟩

#print axioms strict_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def strictTable := seqTable lowerTable (mirrorTable subTable) (fun _ => .next)

def strictTime (d : ℕ) (xs : List ℚ) := lowerWork xs+2+1+ratioCost d xs

theorem strict_run (xs : List ℚ) (d : ℕ) (a t z v : Tape) :
    Stops strictTable (.inl .start,ratioRecords xs.reverse (false::a),unary d ++ (false::t),z,v)
      (.inr .done,(xs.map fun x => strictAnswer x d) ++ a,t,z,v) (strictTime d xs) := by
  have start := lower_batch xs a (unary d ++ (false::t)) z v
  have stop := mirror_stops (strict_batch xs d v t z a)
  exact seq_stops (q := mirrorTable subTable) (fun _ => .next) start stop

#print axioms strict_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
