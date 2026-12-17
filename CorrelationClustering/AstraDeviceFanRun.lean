import CorrelationClustering.AstraDeviceRowFan
import CorrelationClustering.AstraDeviceRowLoop

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem fan_many (k : ℕ) (x a z u : Tape) :
    drive fanTable (k*(4*x.length+4)) (.next,a,x.reverse,unary k ++ (false::z),u) =
      some (.next,repeatedMask true (unary x.length) k a,x.reverse,false::z,
        repeatedMask false x k u) := by
  induction k generalizing a u with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    have h := fan_one x a (unary k ++ (false::z)) u
    rw [show unary (k+1) ++ (false::z) = true::(unary k ++ (false::z)) by rfl,drive_join _ h]
    exact ih _ _

#print axioms fan_many
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def fanCost (n k : ℕ) := k*(4*n+5)+2*n+5

theorem fan_run (k : ℕ) (z u : Tape) :
    Stops fanTable (.start,[],[],z,unary k ++ (false::u))
      (.done,repeatedMask true (unary u.length) k [],[false],z,repeatedMask false u k [])
      (fanCost u.length k) := by
  let a := repeatedMask true (unary u.length) k []
  let v := repeatedMask false u k []
  have drop (x : Tape) : Stops fanTable (.erase,a,x,z,v) (.done,a,[false],z,v) (x.length+1) := by
    induction x with
    | nil => exact ⟨rfl,rfl⟩
    | cons b x ih => exact ⟨ih.1,rfl⟩
  have last : Stops fanTable (.next,a,u.reverse,false::z,v) (.done,a,[false],z,v)
      (u.reverse.length+2) := ⟨(drop _).1,rfl⟩
  rw [List.length_reverse] at last
  have start : drive fanTable 1 (.start,[],[],z,unary k ++ (false::u)) =
      some (.count,[],[],false::z,unary k ++ (false::u)) := rfl
  have load := fan_load (unary k ++ (false::z)) [] u
  rw [List.append_nil] at load
  rw [show fanCost u.length k =
    1+((k+1)+((u.length+1)+(k*(4*u.length+4)+(u.length+2)))) by unfold fanCost; ring]
  exact stops_after start (stops_after (fan_count k (false::z) u)
    (stops_after load (stops_after (fan_many k u [] z []) last)))

#print axioms fan_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def assembleRow := seqTable rowPack fanTable (fun _ => FanPC.start)

theorem fan_pack (x t u : Tape) (xs : List Tape) :
    Stops assembleRow (.inl .start,protect x.reverse t,passStream xs,[],u)
      (.inr .done,repeatedMask true (unary u.length) xs.length [],[false],
        passStack x t xs [],repeatedMask false u xs.length [])
      (rowPackCost x t xs + 1 + fanCost u.length xs.length) := by
  exact seq_stops (q := fanTable) (fun _ => FanPC.start) (row_pack x t u xs)
    (fan_run xs.length _ u)

#print axioms fan_pack
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
