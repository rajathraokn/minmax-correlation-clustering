import CorrelationClustering.AstraDeviceMarshal

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem marshal_size (k : ℕ) (a t z v : Tape) :
    Stops marshal (.move,a,t,unary k ++ (false::z),v)
      (.done,unary k ++ a,t,z,v) (k+1) := by
  induction k generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [show unary (k+1) ++ a = unary k ++ (true::a) by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ⟨(ih (true::a)).1,rfl⟩

#print axioms marshal_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def passRecords : List (GridPass n) → Tape
  | [] => [false]
  | p::ps => true :: (packedMask p.2 ++ protect (rowInput id none p.1.val.rows []) (passRecords ps))

def marshalCost (ps : List (GridPass n)) :=
  2*(passStream (ps.map passPrefix)).length+ps.length*(2*n+1)+n+1

theorem marshal_list (ps : List (GridPass n)) (t z v : Tape) :
    Stops marshal (.next,passRecords ps,t,unary n ++ (false::z),v)
      (.done,unary n,t,z,passBits (passStream (ps.map passPrefix)) v)
      (marshalCost ps) := by
  induction ps generalizing v with
  | nil =>
    have h := marshal_size n [] t z (true::false::v)
    rw [List.append_nil] at h
    have start : drive marshal 2 (.next,[false],t,unary n ++ (false::z),v) =
        some (.move,[],t,unary n ++ (false::z),true::false::v) := rfl
    rw [show marshalCost (n := n) [] = 2+(n+1) by simp [marshalCost,passStream]; omega]
    exact stops_after start h
  | cons p ps ih =>
    let y := rowInput id none p.1.val.rows []
    have h := marshal_one (packedMask p.2) y (passRecords ps) t z v
    have len : (packedMask p.2).length = n := by simp [packedMask]
    dsimp only at h
    rw [len] at h
    have cost : marshalCost (p::ps) = (10*n+8*y.length+13)+marshalCost ps := by
      unfold marshalCost
      rw [List.map_cons,passStream,List.length_cons,protect_length,passPrefix,
        protect_length,protect_length,List.length_reverse,len,List.length_nil,List.length_cons]
      unfold y
      ring
    rw [cost,List.map_cons,passStream,passPrefix,pass_chunk]
    exact stops_after h (ih _)

#print axioms marshal_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem marshal_run (ps : List (GridPass n)) (t z v : Tape) :
    Stops marshal (.start,passRecords ps,t,unary n ++ (false::z),v)
      (.done,unary n,t,z,protect (passStream (ps.map passPrefix)).reverse v)
      (1+marshalCost ps) := by
  have start : drive marshal 1 (.start,passRecords ps,t,unary n ++ (false::z),v) =
      some (.next,passRecords ps,t,unary n ++ (false::z),false::v) := rfl
  rw [← pass_bits]
  exact stops_after start (marshal_list ps t z _)

#print axioms marshal_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sourceReader := seqTable ingest marshal (fun _ => MarshalPC.start)

def sourceRecords (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) :=
  inputRecords U tab (passRecords ps)

def readerCost (ps : List (GridPass n)) (tab : RetainTable n) :=
  ingestCost tab+1+(1+marshalCost ps)

/-- A single input tape. No auxiliary stacks are preloaded. -/
theorem source_run (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) :
    Stops sourceReader (.inl .width,sourceRecords ps U tab,[],[],[])
      (.inr .done,sharedInput ps U tab) (readerCost ps tab) := by
  exact seq_stops (q := marshal) (fun _ => MarshalPC.start)
    (ingest_run U tab (passRecords ps)) (marshal_run ps _ _ _)

#print axioms source_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
