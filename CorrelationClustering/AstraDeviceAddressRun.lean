import CorrelationClustering.AstraDeviceAddresses

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def pushChunk (x t : Tape) := tagged x.reverse ++ t

theorem push_chunk (x y t : Tape) : pushChunk (x ++ y) t = pushChunk y (pushChunk x t) := by
  simp only [pushChunk,List.reverse_append,tagged,List.flatMap_append,List.append_assoc]

#print axioms push_chunk
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def idChunk (x : Tape) := true::(x ++ x)

theorem address_one (x a t z v : Tape) :
    drive addressTable (9*x.length+5) (.next,true::a,t,z,protect x.reverse v) =
      some (.next,a,pushChunk (idChunk x) t,z,v) := by
  have c := address_copy x.reverse (false::a) (true::true::t) (false::z) v
  rw [List.reverse_reverse,List.length_reverse,← tagged_protect x a,← tagged_protect x z] at c
  have g := address_first x a (true::true::t) (protect x z) v
  have h := address_second x a (pushChunk x (true::true::t)) z v
  rw [show idChunk x = [true] ++ (x ++ x) by rfl,push_chunk,push_chunk,
    show 9*x.length+5 = (3*x.length+1+(3*x.length+1+(3*x.length+1)))+2 by omega]
  exact (drive_join _ c (3*x.length+1+(3*x.length+1))).trans
    ((drive_join _ g (3*x.length+1)).trans h)

#print axioms address_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def idChunks (cs : List (Fin n)) := cs.flatMap fun i => idChunk (wordBits (some i))

theorem address_list (cs : List (Fin n)) (t z v : Tape) :
    Stops addressTable (.next,unary cs.length ++ [false],t,z,candidates cs v)
      (.done,[],pushChunk (idChunks cs) t,z,v) (cs.length*(9*labelWidth n+5)+1) := by
  induction cs generalizing t with
  | nil => rw [List.length_nil,zero_mul]; exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    let x := wordBits (some c)
    have h := address_one x (unary cs.length ++ [false]) t z (candidates cs v)
    rw [show x.length = labelWidth n from field_length _ _] at h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _),Nat.add_assoc,idChunks,
      List.flatMap_cons,push_chunk]
    exact stops_after h (ih _)

#print axioms address_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def addresses := seqTable counter addressTable (fun _ => AddressPC.start)
def addressTime (n : ℕ) :=
  countCost n (labelWidth n)+1+(n+1+(n*(9*labelWidth n+5)+1))

theorem address_run (n : ℕ) (t v : Tape) :
    let x := wordBits (n := n) none
    Stops addresses (.inl .start,unary n,t,x,v)
      (.inr .done,[],pushChunk (idChunks (List.finRange n)) (false::t),x,v) (addressTime n) := by
  intro x
  have c := counter_run n x t v
  dsimp only at c
  rw [show x.length = labelWidth n from field_length _ _,vertex_stream] at c
  have h := address_list (List.finRange n) (false::t) x v
  rw [List.length_finRange] at h
  exact seq_stops (q := addressTable) (fun _ => AddressPC.start) c
    (stops_after (address_count n [false] t x (candidates (List.finRange n) v)) h)

#print axioms address_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
