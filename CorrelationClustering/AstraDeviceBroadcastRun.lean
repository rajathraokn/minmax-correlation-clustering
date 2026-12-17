import CorrelationClustering.AstraDeviceBroadcast

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem broadcast_one (x a t z v : Tape) :
    drive broadcast (4*t.length+8*x.length+6)
      (.next,a,t.reverse,true::z,protect x.reverse v) =
      some (.next,true::protect (protect x.reverse t) a,t.reverse,z,v) := by
  have h := broadcast_pool t.reverse [] a z (protect x.reverse v)
  have g := broadcast_back t [] (false::protect t a) z (protect x.reverse v)
  have b := broadcast_read x.reverse [] (protect (protect [] t) a) t.reverse z v
  have c := broadcast_key x [] a t t.reverse z v
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h g b c
  have start : drive broadcast 2 (.next,a,t.reverse,true::z,protect x.reverse v) =
      some (.pool,protect [] a,t.reverse,protect [] z,protect x.reverse v) := rfl
  change _ = some (BroadcastPC.read,protect (protect [] t) a,t.reverse,protect [] z,protect x.reverse v) at g
  rw [show 4*t.length+8*x.length+6 = 2+((2*t.length+1)+((2*t.length+1)+
    ((3*x.length+1)+(5*x.length+1)))) by omega,drive_join _ start,drive_join _ h,
    drive_join _ g,drive_join _ b]
  exact c

#print axioms broadcast_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centreStack (t : Tape) (cs : List (Fin n)) (a : Tape) :=
  cs.foldl (fun w c => true :: protect (protect (wordBits (some c)).reverse t) w) a

theorem broadcast_rows (cs : List (Fin n)) (a t v : Tape) :
    Stops broadcast (.next,a,t.reverse,unary cs.length ++ [false],candidates cs v)
      (.done,centreStack t cs a,[],[],v)
      (cs.length*(4*t.length+8*labelWidth n+6)+(t.length+2)) := by
  induction cs generalizing a with
  | nil =>
    have clear (u : Tape) : Stops broadcast (.clear,a,u,[],v) (.done,a,[],[],v) (u.length+1) := by
      induction u with
      | nil => exact ⟨rfl,rfl⟩
      | cons b u ih => exact ⟨ih.1,rfl⟩
    have h := clear t.reverse
    rw [List.length_reverse] at h
    rw [List.length_nil,zero_mul,zero_add]
    exact ⟨h.1,rfl⟩
  | cons c cs ih =>
    have h := broadcast_one (wordBits (some c)) a t (unary cs.length ++ [false]) (candidates cs v)
    rw [show (wordBits (some c)).length = labelWidth n by exact field_length _ _] at h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _),Nat.add_assoc]
    exact stops_after h (ih _)

#print axioms broadcast_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem broadcast_load (n : ℕ) (x t v : Tape) :
    drive broadcast (x.length+1+(n+1)) (.erase,[false],t,x,unary n ++ (false::v)) =
      some (.next,[],t,unary n ++ [false],v) := by
  have read (k j : ℕ) :
      drive broadcast (k+1) (.load,[],t,unary j ++ [false],unary k ++ (false::v)) =
        some (.next,[],t,unary (k+j) ++ [false],v) := by
    induction k generalizing j with
    | zero => rw [zero_add j]; rfl
    | succ k ih => rw [Nat.succ_add k j]; exact ih (j+1)
  induction x with
  | nil => rw [Nat.add_comm]; exact read n 0
  | cons b x ih =>
    rw [List.length_cons,show x.length+1+1+(n+1) = x.length+1+(n+1)+1 by omega]
    exact ih

#print axioms broadcast_load
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def broadcastCost (n w t : ℕ) :=
  countCost n w+1+(w+1+(n+1)+(n*(4*t+8*w+6)+(t+2)))

def broadcastTable := seqTable counter broadcast (fun _ => BroadcastPC.erase)

theorem broadcast_run (n : ℕ) (t v : Tape) :
    Stops broadcastTable (.inl .start,unary n,t.reverse,unary (labelWidth n),v)
      (.inr .done,centreStack t (List.finRange n) [],[],[],v)
      (broadcastCost n (labelWidth n) t.length) := by
  have len : (unary (labelWidth n)).length = labelWidth n := List.length_replicate
  have h := counter_run n (unary (labelWidth n)) t.reverse v
  dsimp only at h
  rw [len,vertex_stream] at h
  have a := broadcast_load n (unary (labelWidth n)) t.reverse (candidates (List.finRange n) v)
  rw [len] at a
  have b := broadcast_rows (List.finRange n) [] t v
  rw [List.length_finRange] at b
  exact seq_stops (q := broadcast) (fun _ => BroadcastPC.erase) h (stops_after a b)

#print axioms broadcast_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
