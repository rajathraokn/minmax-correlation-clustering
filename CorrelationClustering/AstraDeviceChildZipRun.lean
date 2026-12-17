import CorrelationClustering.AstraDeviceChildZipList

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def zipTime (n : ℕ) := n*(10*labelWidth n+6)+1+(n*(4*labelWidth n+2)+1)

theorem child_zip_run (f : Fin n → Fin n) (t : Tape) :
    let xs := List.finRange n
    Stops zipRows (.next,[],writtenIds (xs.map f) t,[],writtenIds xs [])
      (.done,[],true::rawRows (wireAnswers f xs) (false::t),[],[]) (zipTime n) := by
  intro xs
  have len : xs.length = n := List.length_finRange
  have g := child_zip_list f xs.reverse [] t
  rw [List.length_reverse,len,List.reverse_reverse,List.append_nil,List.map_reverse,
    reclaim_written,reclaim_written] at g
  have h := child_zip_out (rawRows (wireAnswers f xs) []).reverse (false::t)
  rw [List.reverse_reverse,← child_raw_append,List.length_reverse,child_raw_length,len,
    List.length_nil,Nat.add_zero] at h
  exact stops_after g h

#print axioms child_zip_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def childWire := seqTable childKeys zipRows (fun _ => .next)
def childWireTime (n : ℕ) := childKeyTime n+1+zipTime n

theorem child_wire (f : Fin n → Fin n) (t : Tape) (hn : 0 < n) :
    let xs := List.finRange n
    Stops childWire (.inl (.inl .count),[],t,[],writtenIds (xs.map f) [])
      (.inr .done,[],true::rawRows (wireAnswers f xs) (false::t),[],[]) (childWireTime n) := by
  intro xs
  exact seq_stops (q := zipRows) (fun _ => .next)
    (child_keys (xs.map f) t hn (by simp [xs])) (child_zip_run f t)

#print axioms child_wire
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_wire_time (n : ℕ) : childWireTime n ≤ 96*(n+2)^3 := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold childWireTime childKeyTime measureTime leafTransfer zipTime
  nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),leaf_time n]

#print axioms child_wire_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
