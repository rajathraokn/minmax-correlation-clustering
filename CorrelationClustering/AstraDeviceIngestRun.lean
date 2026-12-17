import CorrelationClustering.AstraDeviceIngest

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem ingest_one (x y a t z v : Tape) :
    let s := unary x.length ++ (false::z)
    drive ingest (3*x.length+2*y.length+4)
      (.next,true::(x ++ protect y a),t,s,v) =
      some (.next,a,(protect y []).reverse ++ ((protect x []).reverse ++ (true::t)),s,v) := by
  intro s
  have start : drive ingest 1 (.next,true::(x ++ protect y a),t,s,v) =
      some (.key,x ++ protect y a,true::t,s,false::v) := rfl
  rw [show 3*x.length+2*y.length+4 =
    1+((2*x.length+1)+((x.length+1)+(2*y.length+1))) by omega,drive_join _ start]
  unfold s
  rw [drive_join _ (ingest_key x _ _ z _),drive_join _ (ingest_restore x.length _ _ _ v)]
  exact ingest_data _ _ _ _ _

#print axioms ingest_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def childRecords : RetainTable n → Tape → Tape
  | [], a => false::a
  | (P,b)::bs, a => true :: (packedMask P ++ protect (childData b.1) (childRecords bs a))

theorem ingest_list (tab : RetainTable n) (a t z v : Tape) :
    let s := unary n ++ (false::z)
    Stops ingest (.next,childRecords tab a,t,s,v)
      (.done,a,(commonPool tab).reverse ++ t,s,v)
      ((commonPool tab).length+tab.length*(n+1)+1) := by
  intro s
  induction tab generalizing t with
  | nil => simp only [commonPool,List.length_nil,zero_mul,zero_add]; exact ⟨rfl,rfl⟩
  | cons p tab ih =>
    obtain ⟨P,b⟩ := p
    have h := ingest_one (packedMask P) (childData b.1) (childRecords tab a) t z v
    have len : (packedMask P).length = n := by simp [packedMask]
    dsimp only at h
    rw [len] at h
    rw [commonPool,List.length_cons,protect_length,protect_length,len,List.length_cons,
      show 2*n+1+(2*(childData b.1).length+1+(commonPool tab).length)+1+
        (tab.length+1)*(n+1)+1 = (3*n+2*(childData b.1).length+4)+
        ((commonPool tab).length+tab.length*(n+1)+1) by ring]
    have eq (x u : Tape) : protect x u = protect x [] ++ u := by simp [protect]
    rw [eq (packedMask P),eq (childData b.1),List.reverse_cons,List.reverse_append,
      List.reverse_append,List.append_assoc,List.append_assoc,List.append_assoc]
    exact stops_after h (ih _)

#print axioms ingest_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def ingestCost (tab : RetainTable n) :=
  2*labelWidth n+1+(2*n+1+((commonPool tab).length+tab.length*(n+1)+1))

def inputRecords (U : Finset (Fin n)) (tab : RetainTable n) (a : Tape) :=
  protect (wordBits (n := n) none) (protect (packedMask U).reverse (childRecords tab a))

theorem ingest_run (U : Finset (Fin n)) (tab : RetainTable n) (a : Tape) :
    Stops ingest (.width,inputRecords U tab a,[],[],[])
      (.done,a,(commonPool tab).reverse,unary n ++ (false::unary (labelWidth n)),packedMask U)
      (ingestCost tab) := by
  have h := ingest_width (wordBits (n := n) none)
    (protect (packedMask U).reverse (childRecords tab a)) [] []
  have g := ingest_mask (packedMask U).reverse (childRecords tab a) (false::unary (labelWidth n)) []
  have b := ingest_list tab a [] (unary (labelWidth n)) (packedMask U)
  rw [show (wordBits (n := n) none).length = labelWidth n by exact field_length _ _,List.append_nil] at h
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,
    show (packedMask U).length = n by simp [packedMask]] at g
  dsimp only at b
  rw [List.append_nil] at b
  exact stops_after h (stops_after g b)

#print axioms ingest_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
