import CorrelationClustering.AstraDeviceResidueLoad

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Consume the requests from last to first so each new record can be
   pushed on top of the records already written. -/
def limitControls : List RadiusQuery → Tape → Tape
  | [],t => t
  | q::qs,t => limitControls qs (true::limitControl q t)

def limitFeeds : List RadiusQuery → Tape → Tape
  | [],z => z
  | q::qs,z => limitFeeds qs (limitFeed q z)

def limitWork (qs : List RadiusQuery) := (qs.map fun q => limitFee q+2).sum

def limitBatch := series limitCycle (.inl .start)

theorem limit_records (qs : List RadiusQuery) (a t z v : Tape) :
    drive limitBatch (limitWork qs)
      (.inr false,false::a,limitControls qs t,limitFeeds qs z,v) =
      some (.inr false,radiusRecords qs a,t,z,v) := by
  induction qs generalizing t z with
  | nil => rfl
  | cons q qs ih =>
    rw [show limitWork (q::qs) = limitFee q+2+limitWork qs from rfl,add_comm,
      limitControls,limitFeeds,drive_join _ (ih _ _)]
    exact series_one (limit_cycle q (radiusRecords qs a) t z v)

def limitInput (cs : List (Fin n)) (qs : List RadiusQuery) (d : ℕ) (t z v : Tape) : Four Tape :=
  let centerTape := (writtenIds cs [false]).reverse
  ([false],limitControls qs (false::(unary d ++ false::protect centerTape t)),
    limitFeeds qs (protect (qs.map radiusSign).reverse (unary n ++ false::z)),v)

theorem limit_batch (cs : List (Fin n)) (qs : List RadiusQuery) (d : ℕ) (t z v : Tape) :
    Stops limitBatch (.inr false,limitInput cs qs d t z v)
      (.inr true,thresholdInput cs qs d t z v) (limitWork qs+1) := by
  let y := unary d ++ false::protect (writtenIds cs [false]).reverse t
  let u := protect (qs.map radiusSign).reverse (unary n ++ false::z)
  have g := limit_records qs [] (false::y) u v
  refine ⟨?_,rfl⟩
  exact (drive_join limitBatch g 1).trans rfl

theorem limit_work (qs : List RadiusQuery) (H : ℕ) (h : 64 ≤ H)
    (hw : radiusFits H qs) (hj : ∀ q ∈ qs, q.2.natAbs ≤ H) :
    limitWork qs ≤ qs.length*(64*H^2) := by
  induction qs with
  | nil => simp [limitWork]
  | cons q qs ih =>
    have w := hw q List.mem_cons_self
    have r := product_rate q H (by omega) (hj q List.mem_cons_self) w
    rw [show limitWork (q::qs) = limitFee q+2+limitWork qs from rfl,List.length_cons,Nat.succ_mul,add_comm]
    refine Nat.add_le_add (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
      (fun p hp => hj p (List.mem_cons_of_mem _ hp))) ?_
    unfold limitFee
    nlinarith

#print axioms limit_records
#print axioms limit_batch
#print axioms limit_work
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
